import TcpProtoSpec.Replies
import TcpProtoSpec.Wire
import TcpSerialEquivalence

/-!
# Two endpoints: the active open completes

RFC 9293 §3.5 (Figure 6, "Basic Three-Way Handshake for Connection
Synchronization"): the active side sends <SYN>, the passive side answers
<SYN,ACK>, and the active side, its SYN acknowledged, enters ESTABLISHED.
This file states that progress over two endless runs, one per endpoint,
each a run of `TcpProtoSpec` by itself, joined by the network between them.

* **The network** (`Carries ra rb`, one direction): every segment `rb`
  takes is one `ra` sent (the same octets, decoded as the segment sent,
  addressed between the two hosts: IP reports no broadcast destination and
  a valid source), and every segment `ra` sends, `rb` takes (a network that
  keeps delivering). Order and duplication are free.
* **The premises.** Both runs are correct logs at every prefix; the passive
  side never sends an initial <SYN> (`passiveOpen`); neither local address
  is a multicast or broadcast address (`Network.localGroup`, MUST-57); the
  passive side's clock grows and it sends the replies it owes
  (`RepliesSent`).
* **Liveness** (`active_established`): once the active side has sent its
  <SYN>, its connection becomes established: its SYN is acknowledged and
  the peer's SYN taken (`established`).

The proof follows the RFC's own steps: the passive side's first segment is
that <SYN>, which it processes in LISTEN and which owes the <SYN,ACK>
(§3.10.7.2, `passive_first`); `Replies.owed_answered` gives that <SYN,ACK>,
whose ACK field is the active side's ISS + 1 (`passive_syn_seg`); in
SYN-SENT the active side processes it (§3.10.7.3: "If SND.UNA < SEG.ACK =<
SND.NXT, then the ACK is acceptable"), and its SYN is then acknowledged
(`active_step`).
-/

namespace TcpProtoSpec.Handshake

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.Replies

/-! ## Sequence numbers near the ISS -/

theorem lt32_iff (s t : UInt32) : lt32 s t = (0 < (t - s).toNat && (t - s).toNat < 2 ^ 31) := by
  rw [← SerialEquivalence.lt32_eq]; rfl

theorem sub_off (s : UInt32) (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    ((s + UInt32.ofNat b) - (s + UInt32.ofNat a)).toNat = (b + 2 ^ 32 - a) % 2 ^ 32 := by
  have hs := s.toNat_lt
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat'] at *
  omega

theorem lt32_off (s : UInt32) (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    lt32 (s + UInt32.ofNat a) (s + UInt32.ofNat b) = (decide (0 < (b + 2 ^ 32 - a) % 2 ^ 32) &&
      decide ((b + 2 ^ 32 - a) % 2 ^ 32 < 2 ^ 31)) := by
  rw [lt32_iff, sub_off s a b ha hb]

theorem le32_off (s : UInt32) (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    le32 (s + UInt32.ofNat a) (s + UInt32.ofNat b) = (decide (a = b) ||
      (decide (0 < (b + 2 ^ 32 - a) % 2 ^ 32) && decide ((b + 2 ^ 32 - a) % 2 ^ 32 < 2 ^ 31))) := by
  unfold le32
  rw [lt32_off s a b ha hb]
  congr 1
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false]
    have hs := s.toNat_lt
    apply decide_eq_false
    intro he
    have := congrArg UInt32.toNat he
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat'] at this
    omega

theorem s_eq (s : UInt32) : s = s + UInt32.ofNat 0 := by simp
theorem s1_eq (s : UInt32) : s + 1 = s + UInt32.ofNat 1 := by simp

/-- An ACK of ISS + 1 against SND.UNA = ISS and SND.NXT = ISS + L, for a
SYN of SEG.LEN L: past SND.UNA, not past SND.NXT. -/
theorem near_iss (s : UInt32) (L : Nat) (h1 : 1 ≤ L) (h2 : L ≤ 65536) :
    lt32 s (s + 1) = true ∧ le32 (s + 1) s = false ∧ lt32 (s + UInt32.ofNat L) (s + 1) = false ∧
    le32 (s + 1) (s + UInt32.ofNat L) = true := by
  rw [s1_eq]
  conv => lhs; arg 1; arg 1; rw [s_eq s]
  conv => rhs; arg 1; arg 1; arg 2; rw [s_eq s]
  rw [lt32_off s 0 1 (by decide) (by decide), le32_off s 1 0 (by decide) (by decide),
    lt32_off s L 1 (by omega) (by decide), le32_off s 1 L (by decide) (by omega)]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

/-! ## The segments of a run -/

theorem mem_rxs_pre {r : Nat → Event} {n : Nat} {y : Rx} :
    y ∈ rxs (pre r n) ↔ ∃ m < n, r m = .received y := by
  simp only [rxs, pre, List.mem_filterMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, ⟨m, hm, rfl⟩, he⟩
    cases hr : r m <;> rw [hr] at he <;> simp [Event.rx?] at he
    subst he
    exact ⟨m, hm, hr⟩
  · rintro ⟨m, hm, hr⟩
    exact ⟨r m, ⟨m, hm, rfl⟩, by rw [hr]; rfl⟩

theorem mem_txs_pre {r : Nat → Event} {n : Nat} {x : Tx} :
    x ∈ txs (pre r n) ↔ ∃ m < n, r m = .sent x := by
  simp only [txs, pre, List.mem_filterMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, ⟨m, hm, rfl⟩, he⟩
    cases hr : r m <;> rw [hr] at he <;> simp [Event.tx?] at he
    subst he
    exact ⟨m, hm, hr⟩
  · rintro ⟨m, hm, hr⟩
    exact ⟨r m, ⟨m, hm, rfl⟩, by rw [hr]; rfl⟩

theorem txs_snoc (tr : List Event) (e : Event) : txs (tr ++ [e]) = txs tr ++ e.tx?.toList := by
  cases e <;> simp [txs, List.filterMap_append, Event.tx?]

theorem rxs_snoc (tr : List Event) (e : Event) : rxs (tr ++ [e]) = rxs tr ++ e.rx?.toList := by
  cases e <;> simp [rxs, List.filterMap_append, Event.rx?]

/-- The peer's SYN segment is a segment received and processed, with SYN. -/
theorem peerSyn_mem {tr : List Event} {ps : Rx} (h : peerSyn tr = some ps) :
    ps ∈ rxs tr ∧ ps.seg.header.flags.syn = true ∧ ps.d.action = .process := by
  unfold peerSyn at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

/-- The first SYN segment processed stays the peer's SYN segment. -/
theorem peerSyn_append {tr : List Event} {ps : Rx} (h : peerSyn tr = some ps) (l : List Event) :
    peerSyn (tr ++ l) = some ps := by
  unfold peerSyn at h ⊢
  rw [show rxs (tr ++ l) = rxs tr ++ rxs l by simp [rxs, List.filterMap_append], List.find?_append, h]
  rfl

theorem pre_add (r : Nat → Event) (n d : Nat) : pre r (n + d) = pre r n ++ (List.range d).map (fun j => r (n + j)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, pre_succ, ih, List.range_succ, List.map_append, List.append_assoc]
    rfl

/-! ## One endless run -/

section Run

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {a : Agreed} {r : Nat → Event}
  (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a (pre r n))
include hv

theorem sendOk_at (m : Nat) (x : Tx) (hx : r m = .sent x) : SendOk net (cfgOf secret) a (pre r m) x := by
  have h := (eventOk_at hv m).2.2.2.2.2.2
  rw [hx] at h
  exact h

theorem recvOk_at (m : Nat) (y : Rx) (hy : r m = .received y) : RecvOk net (cfgOf secret) a (pre r m) y := by
  have h := (eventOk_at hv m).2.2.2.2.2.2
  rw [hy] at h
  exact h

/-- A reset this side sends has no SYN: an owed reply that is a reset has
the form of `RstFormOk`, and this side's own reset is `<SEQ=SND.NXT><CTL=RST>`. -/
theorem rst_no_syn (m : Nat) (x : Tx) (hx : r m = .sent x) (hrst : x.seg.header.flags.rst = true) :
    x.seg.header.flags.syn = false := by
  have h := (sendOk_at hv m x hx).2.1
  unfold SendRules at h
  have h3 := h.2.2.1
  cases ho : owedReplies a (pre r m) with
  | nil =>
    rw [ho] at h3
    exact (h3 hrst).2.2.2
  | cons q rest =>
    rw [ho] at h3
    rcases h3 with hq | ⟨_, _, _, _, hs⟩
    · cases q with
      | ack _ => simp [ReplyOk, hrst] at hq
      | ackData => simp [ReplyOk, hrst] at hq
      | synAck => simp [ReplyOk, hrst] at hq
      | rst o => exact hq.2.2.2.2.1
    · exact hs

/-- SEG.LEN of a SYN this side sends: one for the SYN and at most 65535
octets of data (the IP layer's bound, `maxSegmentLen`); no FIN. -/
theorem syn_segLen (m : Nat) (x : Tx) (hx : r m = .sent x) (hsyn : x.seg.header.flags.syn = true) :
    1 ≤ x.seg.segLen ∧ x.seg.segLen ≤ 65536 := by
  have hs := sendOk_at hv m x hx
  have hrst : x.seg.header.flags.rst = false := by
    cases h : x.seg.header.flags.rst with
    | false => rfl
    | true => rw [rst_no_syn hv m x hx h] at hsyn; cases hsyn
  have hseq := hs.2.1
  unfold SendRules at hseq
  have hss := hseq.1
  unfold SendSequenceOk at hss
  have hka : keepAliveForm (sndState a (pre r m)) x.seg = false := by
    simp [keepAliveForm, hsyn]
  simp only [hka, Bool.false_eq_true, ↓reduceIte] at hss
  have hfin := (hss hrst).1 hsyn
  obtain ⟨_, hmax, _, _, _, os, _, hseg⟩ := (Wire.decode_ok_iff net x.bytes x.seg).1 hs.1.1
  have hdata : x.seg.data.length ≤ x.bytes.length := by
    rw [hseg]; simp [payload]
  have hnet : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
  unfold Segment.segLen
  rw [hsyn, hfin]
  simp only [↓reduceIte, Bool.false_eq_true]
  omega

omit hv in
theorem iss_step (st : SndState) (pe : List Event × Event) {s : UInt32} (h : st.iss = some s) :
    (sndStep a st pe).iss = some s := by
  unfold sndStep
  split
  · split
    · exact h
    · rw [h]
  · split
    · exact h
    · split <;> exact h
  · exact h

omit hv in
/-- ISS, once chosen, stays. -/
theorem iss_stable {n m : Nat} (hnm : n ≤ m) {s : UInt32} (h : (sndState a (pre r n)).iss = some s) :
    (sndState a (pre r m)).iss = some s := by
  induction hnm with
  | refl => exact h
  | step _ ih =>
    rw [pre_succ, ZeroWindow.sndState_append]
    exact iss_step (a := a) _ _ ih

/-- Every SYN segment this side sends carries the ISS (§3.10.1, §3.10.7.2). -/
theorem syn_iss (m : Nat) (x : Tx) (hx : r m = .sent x) (hsyn : x.seg.header.flags.syn = true) :
    (sndState a (pre r (m + 1))).iss = some x.seg.header.seq := by
  have hs := (sendOk_at hv m x hx).2.1
  unfold SendRules at hs
  have hi := hs.2.2.2.1 hsyn
  have hrst : x.seg.header.flags.rst = false := by
    cases h : x.seg.header.flags.rst with
    | false => rfl
    | true => rw [rst_no_syn hv m x hx h] at hsyn; cases hsyn
  rw [pre_succ, ZeroWindow.sndState_append, hx]
  unfold sndStep
  have hka : keepAliveForm (sndState a (pre r m)) x.seg = false := by simp [keepAliveForm, hsyn]
  simp only [hrst, hka, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases hiss : (sndState a (pre r m)).iss with
  | none => simp [Segment.isSyn, hsyn]
  | some i => simp [hi i hiss]

/-- Two SYN segments of one run carry the same sequence number, the ISS. -/
theorem syn_seq_eq (m₁ m₂ : Nat) (x₁ x₂ : Tx) (h₁ : r m₁ = .sent x₁) (h₂ : r m₂ = .sent x₂)
    (hs₁ : x₁.seg.header.flags.syn = true) (hs₂ : x₂.seg.header.flags.syn = true) :
    x₁.seg.header.seq = x₂.seg.header.seq := by
  have e₁ := iss_stable (a := a) (r := r) (show m₁ + 1 ≤ max m₁ m₂ + 1 by omega) (syn_iss hv m₁ x₁ h₁ hs₁)
  have e₂ := iss_stable (a := a) (r := r) (show m₂ + 1 ≤ max m₁ m₂ + 1 by omega) (syn_iss hv m₂ x₂ h₂ hs₂)
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-- Once ISS is `s`, every SYN segment of the run carries `s`. -/
theorem syn_seq_of_iss {n : Nat} {s : UInt32} (h : (sndState a (pre r n)).iss = some s)
    (m : Nat) (x : Tx) (hx : r m = .sent x) (hsyn : x.seg.header.flags.syn = true) :
    x.seg.header.seq = s := by
  have e₁ := iss_stable (a := a) (r := r) (show n ≤ max n (m + 1) by omega) h
  have e₂ := iss_stable (a := a) (r := r) (show m + 1 ≤ max n (m + 1) by omega) (syn_iss hv m x hx hsyn)
  rw [e₁] at e₂
  exact (Option.some.inj e₂).symm

end Run

/-! ## Before any segment is processed -/

/-- No segment received before entry `n` was processed. -/
def NoProcessed (r : Nat → Event) (n : Nat) : Prop :=
  ∀ m < n, ∀ y, r m = .received y → y.d.action ≠ .process

theorem peerSyn_none {r : Nat → Event} {n : Nat} (h : NoProcessed r n) : peerSyn (pre r n) = none := by
  unfold peerSyn
  apply List.find?_eq_none.2
  intro y hy
  obtain ⟨m, hm, hr⟩ := mem_rxs_pre.1 hy
  simp [h m hm y hr]

theorem ourSyns_sent (tr : List Event) (x : Tx) :
    ourSyns (tr ++ [.sent x]) = ourSyns tr ++ (if x.seg.isSyn then [x.seg] else []) := by
  simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append]
  simp [Event.tx?, List.filter_cons]

theorem ourSyns_notSent (tr : List Event) (e : Event) (he : e.tx? = none) :
    ourSyns (tr ++ [e]) = ourSyns tr := by
  simp [ourSyns, txs, List.filterMap_append, he]

/-- The send variables before any segment is processed: SND.UNA is the ISS
and SND.NXT the ISS plus the SEG.LEN of a SYN sent, once a SYN went out
(§3.10.1: "Set SND.UNA to ISS, SND.NXT to ISS+1"). -/
def SynSentShape (st : SndState) (tr : List Event) : Prop :=
  st.synAcked = false ∧
  ((st.iss = none ∧ ourSyns tr = []) ∨
   ∃ s L, st.iss = some s ∧ st.una = s ∧ 1 ≤ L ∧ L ≤ 65536 ∧ st.nxt = s + UInt32.ofNat L)

section Run

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {a : Agreed} {r : Nat → Event}
  (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a (pre r n))
include hv

omit hv in
theorem phase_noProcessed {n : Nat} (h : NoProcessed r n) :
    phase a (pre r n) = if (ourSyns (pre r n)).isEmpty then .start else .synSent := by
  unfold phase established
  rw [peerSyn_none h]
  simp

omit hv in
theorem synced_noProcessed {n : Nat} (h : NoProcessed r n) : synced a (pre r n) = false := by
  unfold synced
  rw [phase_noProcessed h]
  by_cases h' : (ourSyns (pre r n)).isEmpty <;> simp [h']

/-- **SYN-SENT.** Until a segment is processed, SND.UNA is the ISS and
SND.NXT is the ISS plus the SEG.LEN of a SYN this side sent. -/
theorem shape_inv : ∀ n, NoProcessed r n → SynSentShape (sndState a (pre r n)) (pre r n) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | succ m ih =>
    intro hnp
    have hnp' : NoProcessed r m := fun j hj y hy => hnp j (by omega) y hy
    obtain ⟨hack, hst⟩ := ih hnp'
    unfold SynSentShape
    rw [pre_succ, ZeroWindow.sndState_append]
    cases hr : r m with
    | received y =>
      have hna := hnp m (by omega) y hr
      have hstep : sndStep a (sndState a (pre r m)) (pre r m, .received y) = sndState a (pre r m) := by
        unfold sndStep
        simp [hna]
      rw [hstep, ourSyns_notSent _ _ rfl]
      exact ⟨hack, hst⟩
    | sent x =>
      cases hrst : x.seg.header.flags.rst with
      | true =>
        have hstep : sndStep a (sndState a (pre r m)) (pre r m, .sent x) = sndState a (pre r m) := by
          unfold sndStep
          simp [hrst]
        have hsyn := rst_no_syn hv m x hr hrst
        rw [hstep, ourSyns_sent]
        simp only [Segment.isSyn, hsyn, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact ⟨hack, hst⟩
      | false =>
        have hs := (sendOk_at hv m x hr).2.1
        unfold SendRules at hs
        have hsyn : x.seg.header.flags.syn = true := by
          cases h : x.seg.header.flags.syn with
          | true => rfl
          | false =>
            have := (hs.2.2.2.2.2.2.1 h hrst).1
            rw [synced_noProcessed (a := a) hnp'] at this
            cases this
        obtain ⟨hL1, hL2⟩ := syn_segLen hv m x hr hsyn
        have hka : keepAliveForm (sndState a (pre r m)) x.seg = false := by simp [keepAliveForm, hsyn]
        rw [ourSyns_sent]
        unfold sndStep
        simp only [hrst, hka, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rcases hst with ⟨hnone, _⟩ | ⟨s, L, hiss, huna, h1, h2, hnxt⟩
        · rw [hnone]
          simp only [Segment.isSyn, hsyn, ↓reduceIte]
          exact ⟨hack, .inr ⟨x.seg.header.seq, x.seg.segLen, rfl, rfl, hL1, hL2, rfl⟩⟩
        · have hseq := hs.2.2.2.1 hsyn s hiss
          simp only [hiss, hseq]
          by_cases hlt : lt32 (sndState a (pre r m)).nxt (s + UInt32.ofNat x.seg.segLen) = true
          · exact ⟨hack, .inr ⟨s, x.seg.segLen, rfl, huna, hL1, hL2, by simp [hlt]⟩⟩
          · exact ⟨hack, .inr ⟨s, L, rfl, huna, h1, h2, by simp only [hlt]; exact hnxt⟩⟩
    | closed t c =>
      have hstep : sndStep a (sndState a (pre r m)) (pre r m, .closed t c) = sndState a (pre r m) := rfl
      rw [hstep, ourSyns_notSent _ _ rfl]; exact ⟨hack, hst⟩
    | cwndReduced t =>
      have hstep : sndStep a (sndState a (pre r m)) (pre r m, .cwndReduced t) = sndState a (pre r m) := rfl
      rw [hstep, ourSyns_notSent _ _ rfl]; exact ⟨hack, hst⟩
    | pathMtuReduced t k =>
      have hstep : sndStep a (sndState a (pre r m)) (pre r m, .pathMtuReduced t k) = sndState a (pre r m) := rfl
      rw [hstep, ourSyns_notSent _ _ rfl]; exact ⟨hack, hst⟩
    | pathMtuConfirmed t k =>
      have hstep : sndStep a (sndState a (pre r m)) (pre r m, .pathMtuConfirmed t k) = sndState a (pre r m) := rfl
      rw [hstep, ourSyns_notSent _ _ rfl]; exact ⟨hack, hst⟩
    | pathProbeRequested t y k =>
      have hstep : sndStep a (sndState a (pre r m)) (pre r m, .pathProbeRequested t y k) = sndState a (pre r m) := rfl
      rw [hstep, ourSyns_notSent _ _ rfl]; exact ⟨hack, hst⟩
    | closeRequested t =>
      have hstep : sndStep a (sndState a (pre r m)) (pre r m, .closeRequested t) = sndState a (pre r m) := rfl
      rw [hstep, ourSyns_notSent _ _ rfl]; exact ⟨hack, hst⟩

/-- Before any segment is processed, a segment taken is a SYN: in LISTEN
only a <SYN> is (§3.10.7.2), in SYN-SENT only a segment with SYN
(§3.10.7.3 "Fifth, if neither of the SYN or RST bits is set, then drop the
segment"). -/
theorem processed_syn {i : Nat} (hnp : NoProcessed r i) (y : Rx) (hy : r i = .received y)
    (hproc : y.d.action = .process) : y.seg.header.flags.syn = true := by
  have hrecv := recvOk_at hv i y hy
  have hact := hrecv.2.2.2.2.2.2.2.1
  split at hact
  · rw [hproc] at hact; cases hact
  · unfold ActionOk at hact
    rw [phase_noProcessed hnp] at hact
    by_cases hemp : (ourSyns (pre r i)).isEmpty = true
    · simp only [hemp, ↓reduceIte] at hact
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hact
      have := hact.1
      simp only [Segment.isInitialSyn, Bool.and_eq_true] at this
      exact this.1
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hact
      clear hrecv
      by_contra hns
      simp only [Bool.not_eq_true] at hns
      split_ifs at hact <;> simp_all

/-- **The active side's step (§3.10.7.3).** Before it has processed any
segment, the active side takes a <SYN,ACK> whose ACK field is its ISS + 1:
in SYN-SENT that ACK is acceptable ("If SND.UNA < SEG.ACK =< SND.NXT, then
the ACK is acceptable"), the segment is processed, the peer's SYN is taken
and this side's SYN is acknowledged, so the connection is established. -/
theorem active_step {i : Nat} (hnp : NoProcessed r i) (hloc : net.localGroup = false)
    (y : Rx) (hy : r i = .received y) (hfacts : y.arrival.broadcastDestination = false ∧ y.arrival.sourceValid = true)
    (hsyn : y.seg.header.flags.syn = true) (hack : y.seg.header.flags.ack = true)
    (hrst : y.seg.header.flags.rst = false) (sA : UInt32)
    (hiss : ∀ m x, r m = .sent x → x.seg.header.flags.syn = true → x.seg.header.seq = sA)
    (hak : y.seg.header.ack = sA + 1) :
    y.d.action = .process ∧ established a (pre r (i + 1)) = true := by
  have hrecv := recvOk_at hv i y hy
  have hact := hrecv.2.2.2.2.2.2.2.1
  have hdisc : (discardsSyn y.arrival || (y.seg.header.flags.syn && net.localGroup)) = false := by
    simp [discardsSyn, hfacts.1, hfacts.2, hloc]
  rw [hdisc] at hact
  simp only [Bool.false_eq_true, ↓reduceIte] at hact
  obtain ⟨hsa, hshape⟩ := shape_inv hv i hnp
  unfold ActionOk at hact
  rw [phase_noProcessed hnp] at hact
  by_cases hemp : (ourSyns (pre r i)).isEmpty = true
  · simp only [hemp, ↓reduceIte] at hact
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hact
    have := hact.1
    simp [Segment.isInitialSyn, hack] at this
  · rcases hshape with ⟨_, hos⟩ | ⟨s, L, hiss', huna, hL1, hL2, hnxt⟩
    · rw [hos] at hemp; simp at hemp
    · -- The ISS is the sequence number of this side's SYN, sA.
      have hsA : s = sA := by
        obtain ⟨seg, hseg⟩ := List.exists_mem_of_ne_nil (ourSyns (pre r i)) (by simpa using hemp)
        simp only [ourSyns, List.mem_filter, List.mem_map] at hseg
        obtain ⟨⟨x, hx, rfl⟩, hxs⟩ := hseg
        obtain ⟨m, _, hm⟩ := mem_txs_pre.1 hx
        rw [← hiss m x hm hxs]
        exact (syn_seq_of_iss hv hiss' m x hm hxs).symm
      subst hsA
      obtain ⟨n1, n2, n3, n4⟩ := near_iss s L hL1 hL2
      have hproc : y.d.action = .process := by
        simp only [hemp, Bool.false_eq_true, ↓reduceIte, hrst, Bool.and_false] at hact
        rw [hiss', hnxt, hak, hack] at hact
        simp only [Option.getD_some, n2, n3, Bool.false_eq_true, or_self, and_false, ↓reduceIte,
          hsyn] at hact
        exact hact
      refine ⟨hproc, ?_⟩
      unfold established
      have hps : peerSyn (pre r (i + 1)) = some y := by
        unfold peerSyn
        rw [pre_succ, show rxs (pre r i ++ [r i]) = rxs (pre r i) ++ [y] by
          simp [rxs, List.filterMap_append, hy, Event.rx?], List.find?_append]
        have h0 := peerSyn_none hnp
        unfold peerSyn at h0
        rw [h0]
        simp [Segment.isSyn, hsyn, hproc]
      rw [hps, pre_succ, ZeroWindow.sndState_append, hy]
      unfold sndStep
      simp only [hproc, hack, hiss', beq_self_eq_true, Option.isSome_some, Bool.and_self, ↓reduceIte,
        Bool.true_and]
      rw [huna, hnxt, hak]
      simp [n1, n4]

end Run

/-! ## The network between two endpoints -/

/-- One direction of the network between two endpoints, whose runs are `ra`
and `rb`: every segment `rb` takes is one `ra` sent (the same octets, which
`rb` decodes as the segment `ra` encoded), addressed between the two hosts
(IP reports no broadcast or multicast destination and a valid source,
`StackBoundary.Arrival`); and every segment `ra` sends, `rb` takes: the
network keeps delivering. Order and duplication are free. -/
structure Carries (ra rb : Nat → Event) : Prop where
  taken : ∀ j y, rb j = .received y → ∃ i x, ra i = .sent x ∧ y.bytes = x.bytes ∧ y.seg = x.seg ∧
    y.arrival.broadcastDestination = false ∧ y.arrival.sourceValid = true
  fair : ∀ i x, ra i = .sent x → ∃ j y, rb j = .received y ∧ y.bytes = x.bytes ∧ y.seg = x.seg

/-! ## The passive side -/

section Passive

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {a : Agreed} {rb : Nat → Event}
  (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a (pre rb n))
  (hpass : ∀ n, passiveOpen (pre rb n) = true)
include hv hpass

/-- A passive side sends nothing before its first segment arrives: in
LISTEN it has nothing to answer and opens nothing (§3.10.7.2). -/
theorem passive_quiet (j0 : Nat) (hfirst : ∀ m < j0, ∀ y, rb m ≠ .received y) :
    ∀ m ≤ j0, txs (pre rb m) = [] ∧ rxs (pre rb m) = [] ∧ owedReplies a (pre rb m) = [] := by
  intro m
  induction m with
  | zero => intro _; exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨ht, hrx, ho⟩ := ih (by omega)
    rw [pre_succ]
    cases hr : rb m with
    | received y => exact absurd hr (hfirst m (by omega) y)
    | sent x =>
      exfalso
      have hph : phase a (pre rb m) = .start := by
        simp [phase, established, peerSyn, ourSyns, hrx, ht]
      have hsy : synced a (pre rb m) = false := by simp [synced, hph]
      have hs := (sendOk_at hv m x hr).2.1
      unfold SendRules at hs
      have h3 := hs.2.2.1
      rw [ho] at h3
      have hrst : x.seg.header.flags.rst = false := by
        cases h : x.seg.header.flags.rst with
        | false => rfl
        | true => have := (h3 h).1; simp [abortMayRst, hsy] at this
      have hsyn : x.seg.header.flags.syn = true := by
        cases h : x.seg.header.flags.syn with
        | true => rfl
        | false => have := (hs.2.2.2.2.2.2.1 h hrst).1; rw [hsy] at this; cases this
      have hack : x.seg.header.flags.ack = false := by
        cases h : x.seg.header.flags.ack with
        | false => rfl
        | true => have := (hs.2.2.2.2.2.1 hsyn h).1; simp [peerSyn, hrx] at this
      have hos : ourSyns (pre rb m) = [] := by simp [ourSyns, ht]
      have hp := hpass (m + 1)
      rw [pre_succ, hr, passiveOpen, ourSyns_sent, hos] at hp
      simp [Segment.isSyn, hsyn, Segment.isInitialSyn, hack] at hp
    | closed t c => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | cwndReduced t => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | pathMtuReduced t k => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | pathMtuConfirmed t k => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | pathProbeRequested t y k => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | closeRequested t => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩

/-- **LISTEN (§3.10.7.2).** The passive side's first segment, sent from a
unicast host, is a <SYN>; it is processed, and it owes the <SYN,ACK>
("ISS should be selected and a SYN segment sent of the form
<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"). -/
theorem passive_first (hloc : net.localGroup = false) (j0 : Nat) (hfirst : ∀ m < j0, ∀ y, rb m ≠ .received y)
    (y0 : Rx) (hy0 : rb j0 = .received y0)
    (hfacts : y0.arrival.broadcastDestination = false ∧ y0.arrival.sourceValid = true) :
    y0.d.action = .process ∧ y0.seg.isInitialSyn = true ∧ owedReplies a (pre rb (j0 + 1)) = [.synAck] ∧
      rxs (pre rb (j0 + 1)) = [y0] := by
  obtain ⟨ht, hrx, ho⟩ := passive_quiet hv hpass j0 hfirst j0 (Nat.le_refl _)
  have hph : phase a (pre rb j0) = .start := by
    simp [phase, established, peerSyn, ourSyns, hrx, ht]
  have hrecv := recvOk_at hv j0 y0 hy0
  have hact := hrecv.2.2.2.2.2.2.2.1
  have hdisc : (discardsSyn y0.arrival || (y0.seg.header.flags.syn && net.localGroup)) = false := by
    simp [discardsSyn, hfacts.1, hfacts.2, hloc]
  rw [hdisc] at hact
  simp only [Bool.false_eq_true, ↓reduceIte] at hact
  unfold ActionOk at hact
  rw [hph] at hact
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hact
  obtain ⟨hinit, _, hproc⟩ := hact
  refine ⟨hproc, hinit, ?_, ?_⟩
  · rw [pre_succ, owedReplies_append, ho, hy0]
    simp [owedStep, demandedReply, hproc, hph]
  · rw [pre_succ, hy0]
    simp [rxs, List.filterMap_append, Event.rx?] at hrx ⊢
    exact hrx

/-- A SYN segment of the passive side is a <SYN,ACK> whose ACK field is
its peer's SYN's sequence number + 1 (§3.10.7.2 "<SEQ=ISS><ACK=RCV.NXT>
<CTL=SYN,ACK>", RCV.NXT being SEG.SEQ+1). -/
theorem passive_syn_seg (m : Nat) (z : Tx) (hz : rb m = .sent z) (hsyn : z.seg.header.flags.syn = true) :
    z.seg.header.flags.ack = true ∧ z.seg.header.flags.rst = false ∧
      ∃ ps, peerSyn (pre rb m) = some ps ∧ z.seg.header.ack = ps.seg.header.seq + 1 := by
  have hs := (sendOk_at hv m z hz).2.1
  unfold SendRules at hs
  have hrst : z.seg.header.flags.rst = false := by
    cases h : z.seg.header.flags.rst with
    | false => rfl
    | true => rw [rst_no_syn hv m z hz h] at hsyn; cases hsyn
  have hack : z.seg.header.flags.ack = true := by
    cases h : z.seg.header.flags.ack with
    | true => rfl
    | false =>
      exfalso
      have hp := hpass (m + 1)
      rw [pre_succ, hz] at hp
      simp [passiveOpen, ourSyns_sent, Segment.isSyn, hsyn, Segment.isInitialSyn, h] at hp
  obtain ⟨hps, _, hall⟩ := hs.2.2.2.2.2.1 hsyn hack
  obtain ⟨ps, hps'⟩ := Option.isSome_iff_exists.1 hps
  exact ⟨hack, hrst, ps, hps', hall ps hps'⟩

end Passive

/-! ## The handshake completes -/

/-- **Liveness of the active open.** Two endpoints with endless runs `ra`
(active) and `rb` (passive), each a correct log at every prefix, joined
both ways by a network that keeps delivering (`Carries`), on unicast
addresses; the passive side never sends an initial <SYN>, its clock grows
and it sends the replies it owes (`RepliesSent`). Once the active side has
sent its <SYN>, its connection becomes established: the peer's <SYN,ACK>
is taken and its own SYN acknowledged (RFC 9293 §3.5 Figure 6, §3.10.7.2,
§3.10.7.3). -/
theorem active_established
    {SecretA : Type} {cfgOfA : SecretA → LocalConfig} {secA : SecretA} {netA : Network} {tolA : Nat}
    {aA : Agreed} {ra : Nat → Event}
    {SecretB : Type} {cfgOfB : SecretB → LocalConfig} {secB : SecretB} {netB : Network} {tolB : Nat}
    {aB : Agreed} {rb : Nat → Event}
    (hva : ∀ n, ValidTrace cfgOfA secA netA tolA aA (pre ra n))
    (hvb : ∀ n, ValidTrace cfgOfB secB netB tolB aB (pre rb n))
    (hpass : ∀ n, passiveOpen (pre rb n) = true)
    (hlocA : netA.localGroup = false) (hlocB : netB.localGroup = false)
    (hab : Carries ra rb) (hba : Carries rb ra)
    (htimeB : ∀ t, ∃ n, t ≤ (rb n).time) (hrepB : RepliesSent aB rb)
    (i0 : Nat) (x0 : Tx) (hx0 : ra i0 = .sent x0) (hsyn0 : x0.seg.isInitialSyn = true) :
    ∃ n, established aA (pre ra n) = true := by
  have hsyn0' : x0.seg.header.flags.syn = true := by
    simp only [Segment.isInitialSyn, Bool.and_eq_true] at hsyn0; exact hsyn0.1
  -- Every SYN segment of the active side carries its ISS, `sA`.
  have hissA : ∀ m x, ra m = .sent x → x.seg.header.flags.syn = true → x.seg.header.seq = x0.seg.header.seq :=
    fun m x hm hs => syn_seq_eq hva m i0 x x0 hm hx0 hs hsyn0'
  -- Every SYN segment of the passive side acknowledges `sA`.
  have hsynB : ∀ m z, rb m = .sent z → z.seg.header.flags.syn = true →
      z.seg.header.flags.ack = true ∧ z.seg.header.flags.rst = false ∧
        z.seg.header.ack = x0.seg.header.seq + 1 := by
    intro m z hz hs
    obtain ⟨hack, hrst, ps, hps, hak⟩ := passive_syn_seg hvb hpass m z hz hs
    obtain ⟨hmem, hpsyn, _⟩ := peerSyn_mem hps
    obtain ⟨j, _, hj⟩ := mem_rxs_pre.1 hmem
    obtain ⟨i, xa, hi, _, hseg, _⟩ := hab.taken j ps hj
    rw [hseg] at hpsyn hak
    exact ⟨hack, hrst, by rw [hak, hissA i xa hi hpsyn]⟩
  -- The passive side takes a first segment.
  have hrb : ∃ j y, rb j = .received y := by
    obtain ⟨j, y, hj, _⟩ := hab.fair i0 x0 hx0
    exact ⟨j, y, hj⟩
  classical
  let j0 := Nat.find hrb
  obtain ⟨y0, hy0⟩ := Nat.find_spec hrb
  have hfirst : ∀ m < j0, ∀ y, rb m ≠ .received y := fun m hm y hy => Nat.find_min hrb hm ⟨y, hy⟩
  obtain ⟨_, _, _, _, _, hb1, hb2⟩ := hab.taken j0 y0 hy0
  obtain ⟨_, _, howed, _⟩ := passive_first hvb hpass hlocB j0 hfirst y0 hy0 ⟨hb1, hb2⟩
  -- It sends the <SYN,ACK> it owes.
  obtain ⟨k, z, _, hz, hzr⟩ : ∃ k z, j0 + 1 ≤ k ∧ rb k = .sent z ∧ ReplyOk aB (pre rb k) z.seg .synAck := by
    rcases owed_answered hvb htimeB hrepB 0 (j0 + 1) [] .synAck [] (Nat.le_refl _) (by simpa using howed) with
      h | ⟨h, _⟩
    · exact h
    · cases h
  have hzsyn : z.seg.header.flags.syn = true := hzr.1
  -- The active side takes it.
  obtain ⟨i1, y1, hi1, _, hy1seg⟩ := hba.fair k z hz
  obtain ⟨_, _, _, _, _, hf1, hf2⟩ := hba.taken i1 y1 hi1
  -- Some segment is processed by the active side.
  have hex : ∃ i y, ra i = .received y ∧ y.d.action = .process := by
    by_contra hno
    have hnp : NoProcessed ra i1 := by
      intro m _ y hy hp
      exact hno ⟨m, y, hy, hp⟩
    obtain ⟨hack, hrst, hak⟩ := hsynB k z hz hzsyn
    rw [← hy1seg] at hzsyn hack hrst hak
    exact hno ⟨i1, y1, hi1, (active_step hva hnp hlocA y1 hi1 ⟨hf1, hf2⟩ hzsyn hack hrst _ hissA hak).1⟩
  -- The first one establishes the connection.
  let istar := Nat.find hex
  obtain ⟨ys, hys, hproc⟩ := Nat.find_spec hex
  have hnp : NoProcessed ra istar := by
    intro m hm y hy hp
    exact Nat.find_min hex hm ⟨y, hy, hp⟩
  obtain ⟨m, zs, hzs, _, hseg, hs1, hs2⟩ := hba.taken istar ys hys
  have hsyn := processed_syn hva hnp ys hys hproc
  rw [hseg] at hsyn
  obtain ⟨hack, hrst, hak⟩ := hsynB m zs hzs hsyn
  rw [← hseg] at hsyn hack hrst hak
  exact ⟨istar + 1, (active_step hva hnp hlocA ys hys ⟨hs1, hs2⟩ hsyn hack hrst _ hissA hak).2⟩

end TcpProtoSpec.Handshake
