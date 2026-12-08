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
whose ACK field is RCV.NXT (`passive_syn_seg`), the active side's ISS + 1
while the passive side's RCV.NXT is the peer's ISN + 1 (`hackB`); in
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
    rcases h3 with hq | ⟨_, hany⟩ | ⟨_, _, _, _, hs⟩
    · cases q with
      | ack _ => simp [ReplyOk, hrst] at hq
      | ackData => simp [ReplyOk, hrst] at hq
      | synAck => simp [ReplyOk, hrst] at hq
      | rst o => exact hq.2.2.2.2.1
    · obtain ⟨q', -, hq'⟩ := List.any_eq_true.mp hany
      cases q' with
      | rst o => exact (of_decide_eq_true hq').2.2.2.2.1
      | ack _ => cases hq'
      | ackData => cases hq'
      | synAck => cases hq'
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
      clear hrecv
      by_contra hns
      simp only [Bool.not_eq_true] at hns
      split_ifs at hact <;> simp_all
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hact
      clear hrecv
      by_contra hns
      simp only [Bool.not_eq_true] at hns
      split_ifs at hact <;> simp_all

/-- **The active side's step (§3.10.7.3).** Before it has processed any
segment, once it has sent its SYN, the active side takes a <SYN,ACK> whose ACK
field is its ISS + 1: in SYN-SENT that ACK is acceptable ("If SND.UNA < SEG.ACK
=< SND.NXT, then the ACK is acceptable"), the segment is processed, the peer's
SYN is taken and this side's SYN is acknowledged, so the connection is
established. The <SYN,ACK> leaves room for data (`noSendRoom`; one that
leaves none may be answered with a reset instead, `ActionOk`). -/
theorem active_step {i : Nat} (hnp : NoProcessed r i) (hloc : net.localGroup = false)
    (hsyns : (ourSyns (pre r i)).isEmpty = false)
    (y : Rx) (hy : r i = .received y) (hfacts : y.arrival.broadcastDestination = false ∧
      y.arrival.sourceValid = true ∧ y.arrival.sourceUnspecified = false)
    (hroom : noSendRoom (tsUsedWith (ourTsOffered (pre r i)) y.seg) y.seg = false)
    (hecho : (cfgOf secret).checkSynSentTsEcho = true →
      synSentUnsentEcho (cfgOf secret) (pre r i) y = false)
    (hsyn : y.seg.header.flags.syn = true) (hack : y.seg.header.flags.ack = true)
    (hrst : y.seg.header.flags.rst = false) (sA : UInt32)
    (hiss : ∀ m x, r m = .sent x → x.seg.header.flags.syn = true → x.seg.header.seq = sA)
    (hak : y.seg.header.ack = sA + 1) :
    y.d.action = .process ∧ established a (pre r (i + 1)) = true := by
  have hrecv := recvOk_at hv i y hy
  have hact := hrecv.2.2.2.2.2.2.2.1
  have hdisc : (discardsSyn y.arrival || (y.seg.header.flags.syn && net.localGroup)) = false := by
    simp [discardsSyn, hfacts.1, hfacts.2.1, hfacts.2.2, hloc]
  rw [hdisc] at hact
  simp only [Bool.false_eq_true, ↓reduceIte] at hact
  obtain ⟨hsa, hshape⟩ := shape_inv hv i hnp
  unfold ActionOk at hact
  rw [phase_noProcessed hnp] at hact
  rcases hshape with ⟨_, hos⟩ | ⟨s, L, hiss', huna, hL1, hL2, hnxt⟩
  · rw [hos] at hsyns; simp at hsyns
  · -- The ISS is the sequence number of this side's SYN, sA.
    have hsA : s = sA := by
      obtain ⟨seg, hseg⟩ := List.exists_mem_of_ne_nil (ourSyns (pre r i)) (by simpa using hsyns)
      simp only [ourSyns, List.mem_filter, List.mem_map] at hseg
      obtain ⟨⟨x, hx, rfl⟩, hxs⟩ := hseg
      obtain ⟨m, _, hm⟩ := mem_txs_pre.1 hx
      rw [← hiss m x hm hxs]
      exact (syn_seq_of_iss hv hiss' m x hm hxs).symm
    subst hsA
    obtain ⟨n1, n2, n3, n4⟩ := near_iss s L hL1 hL2
    have hproc : y.d.action = .process := by
      have hnotUnsent : ¬ ((cfgOf secret).checkSynSentTsEcho = true ∧ True ∧
          synSentUnsentEcho (cfgOf secret) (pre r i) y = true) :=
        synSentUnsentEcho_guard_false hecho
      simp only [hsyns, Bool.false_eq_true, ↓reduceIte, hrst, Bool.and_false] at hact
      rw [hiss', hnxt, hak, hack] at hact
      simp only [Option.getD_some, n2, n3, Bool.false_eq_true, or_self, and_false, ↓reduceIte,
        hnotUnsent, hsyn, hroom, false_and, or_false] at hact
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

private theorem timesOk_getElem_le : ∀ (l : List Event), TimesOk l →
    ∀ (i j : Nat), i ≤ j → (hi : i < l.length) → (hj : j < l.length) → l[i].time ≤ l[j].time
  | [], _, _, _, _, hi, _ => by cases hi
  | [_], _, i, j, _, hi, hj => by
    have hi0 : i = 0 := by simp at hi; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0; exact Nat.le_refl _
  | a :: b :: rest, ⟨hab, hrest⟩, i, j, hij, hi, hj => by
    cases i with
    | zero =>
      cases j with
      | zero => exact Nat.le_refl _
      | succ j' =>
        have h1 := timesOk_getElem_le (b :: rest) hrest 0 j' (Nat.zero_le _)
          (Nat.succ_pos _) (by simpa using hj)
        exact Nat.le_trans hab h1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact timesOk_getElem_le (b :: rest) hrest i' j' (by omega)
          (by simpa using hi) (by simpa using hj)

private theorem time_mono {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {r : Nat → Event}
    (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a (pre r n))
    {i j : Nat} (hij : i ≤ j) : (r i).time ≤ (r j).time := by
  have htok := (hv (j + 1)).2.2.2.2.2.2.1
  have h := timesOk_getElem_le (pre r (j + 1)) htok i j hij
    (by simp [pre]; omega) (by simp [pre])
  simpa [pre] using h

/-- One direction of the network between two endpoints, whose runs are `ra`
and `rb`: every segment `rb` takes is one `ra` sent (the same octets, which
`rb` decodes as the segment `ra` encoded), addressed between the two hosts
(IP reports no broadcast or multicast destination and a valid source,
`StackBoundary.Arrival`), and strictly after it was sent on a common clock;
and every segment `ra` sends, `rb` takes: the network keeps delivering.
Order and duplication are free. -/
structure Carries (ra rb : Nat → Event) : Prop where
  taken : ∀ j y, rb j = .received y → ∃ i x, ra i = .sent x ∧ y.bytes = x.bytes ∧ y.seg = x.seg ∧
    y.arrival.broadcastDestination = false ∧ y.arrival.sourceValid = true ∧
    y.arrival.sourceUnspecified = false ∧ x.t < y.t
  fair : ∀ i x, ra i = .sent x → ∃ j y, rb j = .received y ∧ y.bytes = x.bytes ∧ y.seg = x.seg ∧ x.t < y.t

/-! ## The passive side -/

section Passive

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {a : Agreed} {rb : Nat → Event}
  (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a (pre rb n))
  (hpass : ∀ n, !(ourSyns (pre rb n)).any (·.isInitialSyn) = true)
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
      rw [pre_succ, hr, ourSyns_sent, hos] at hp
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

/-- A passive side that receives no ACK and no initial SYN before `j0` stays
quiet in `.start`: it sends nothing, takes no peer SYN, and owes no replies. -/
theorem passive_quiet_no_init (j0 : Nat)
    (hno_ack : ∀ m < j0, ∀ y, rb m = .received y → y.seg.header.flags.ack = false)
    (hfirst : ∀ m < j0, ∀ y, rb m = .received y →
      ¬(y.seg.isInitialSyn = true ∧ y.seg.header.flags.rst = false)) :
    ∀ m ≤ j0, txs (pre rb m) = [] ∧ peerSyn (pre rb m) = none ∧ owedReplies a (pre rb m) = [] := by
  intro m
  induction m with
  | zero => intro _; exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨ht, hps, ho⟩ := ih (by omega)
    have hph : phase a (pre rb m) = .start := by
      simp [phase, established, hps, ourSyns, ht]
    have hsy : synced a (pre rb m) = false := by simp [synced, hph]
    rw [pre_succ]
    cases hr : rb m with
    | received y =>
      have hack_f : y.seg.header.flags.ack = false := hno_ack m (by omega) y hr
      have hnot_init := hfirst m (by omega) y hr
      have hrecv := recvOk_at hv m y hr
      have hact := hrecv.2.2.2.2.2.2.2.1
      have hdrop : y.d.action = .dropSilent := by
        split at hact
        · exact hact
        · unfold ActionOk at hact
          rw [hph] at hact
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hack_f] at hact
          cases hrst : y.seg.header.flags.rst with
          | true => simp only [hrst, ↓reduceIte] at hact; exact hact
          | false =>
            have hnsyn : y.seg.header.flags.syn = false := by
              cases hs : y.seg.header.flags.syn with
              | false => rfl
              | true =>
                exact absurd ⟨by simp [Segment.isInitialSyn, hs, hack_f], hrst⟩ hnot_init
            simp only [hrst, hnsyn, Bool.false_eq_true, ↓reduceIte] at hact
            exact hact
      refine ⟨by rw [txs_snoc, ht]; rfl, ?_, ?_⟩
      · unfold peerSyn; rw [rxs_snoc, Event.rx?, Option.toList_some, List.find?_append]
        change (peerSyn (pre rb m)).or _ = none
        rw [hps]; simp [hdrop]
      · rw [owedReplies_append, ho]
        simp [owedStep, demandedReply, hdrop]
    | sent x =>
      exfalso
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
        | true => have := (hs.2.2.2.2.2.1 hsyn h).1; rw [hps] at this; cases this
      have hos : ourSyns (pre rb m) = [] := by simp [ourSyns, ht]
      have hp := hpass (m + 1)
      rw [pre_succ, hr, ourSyns_sent, hos] at hp
      simp [Segment.isSyn, hsyn, Segment.isInitialSyn, hack] at hp
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
    | pathProbeRequested _ _ _ | closeRequested _ =>
      exact ⟨by rw [txs_snoc, ht]; rfl,
        by unfold peerSyn; rw [rxs_snoc]; simp only [Event.rx?, Option.toList_none, List.append_nil]; exact hps,
        by rw [owedReplies_append, ho]; rfl⟩

/-- **LISTEN (§3.10.7.2).** The passive side's first initial `<SYN>` (with no
prior ACK), sent from a unicast host, is processed and owes `<SYN,ACK>`
("ISS should be selected and a SYN segment sent of the form
<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"). -/
theorem passive_first (hloc : net.localGroup = false) (j0 : Nat)
    (hno_ack : ∀ m < j0, ∀ y, rb m = .received y → y.seg.header.flags.ack = false)
    (hfirst : ∀ m < j0, ∀ y, rb m = .received y →
      ¬(y.seg.isInitialSyn = true ∧ y.seg.header.flags.rst = false))
    (y0 : Rx) (hy0 : rb j0 = .received y0)
    (hinit : y0.seg.isInitialSyn = true) (hrst : y0.seg.header.flags.rst = false)
    (hroom : noSendRoom (tsUsedWith y0.d.timestampOffer y0.seg) y0.seg = false)
    (hfacts : y0.arrival.broadcastDestination = false ∧ y0.arrival.sourceValid = true ∧
      y0.arrival.sourceUnspecified = false) :
    y0.d.action = .process ∧ owedReplies a (pre rb (j0 + 1)) = [.synAck] := by
  obtain ⟨ht, hps, ho⟩ := passive_quiet_no_init hv hpass j0 hno_ack hfirst j0 (Nat.le_refl _)
  have hph : phase a (pre rb j0) = .start := by
    simp [phase, established, hps, ourSyns, ht]
  have hrecv := recvOk_at hv j0 y0 hy0
  have hact := hrecv.2.2.2.2.2.2.2.1
  have hdisc : (discardsSyn y0.arrival || (y0.seg.header.flags.syn && net.localGroup)) = false := by
    simp [discardsSyn, hfacts.1, hfacts.2.1, hfacts.2.2, hloc]
  rw [hdisc] at hact
  simp only [Bool.false_eq_true, ↓reduceIte] at hact
  unfold ActionOk at hact
  rw [hph] at hact
  have hsyn : y0.seg.header.flags.syn = true := by
    simp only [Segment.isInitialSyn, Bool.and_eq_true] at hinit; exact hinit.1
  have hack : y0.seg.header.flags.ack = false := by
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_true'] at hinit; exact hinit.2
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hack, hrst, hsyn, hroom, false_and, or_false] at hact
  refine ⟨hact, ?_⟩
  rw [pre_succ, owedReplies_append, ho, hy0]
  simp [owedStep, demandedReply, hact, hph]

/-- A SYN segment of the passive side is a <SYN,ACK> whose ACK field is
RCV.NXT (§3.10.7.2 "<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"). RCV.NXT is the
peer's SYN's sequence number + 1 until a segment taken in FIN-WAIT-1 moves
it before our SYN is acknowledged (§3.10.7.4). -/
theorem passive_syn_seg (m : Nat) (z : Tx) (hz : rb m = .sent z) (hsyn : z.seg.header.flags.syn = true) :
    z.seg.header.flags.ack = true ∧ z.seg.header.flags.rst = false ∧
      (peerSyn (pre rb m)).isSome = true ∧ RcvNxtOk a (pre rb m) z.seg.header.ack := by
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
      simp [ourSyns_sent, Segment.isSyn, hsyn, Segment.isInitialSyn, h] at hp
  obtain ⟨hps, _, hnxt⟩ := hs.2.2.2.2.2.1 hsyn hack
  exact ⟨hack, hrst, hps, hnxt⟩

end Passive

/-! ## The handshake completes -/

/-- **Liveness of the active open.** Two endpoints with endless runs `ra`
(active) and `rb` (passive), each a correct log at every prefix, joined
both ways by a network that keeps delivering (`Carries`), on unicast
addresses; the passive side never sends an initial <SYN>, its clock grows
and it sends the replies it owes (`RepliesSent`). Once the active side has
sent its <SYN>, its connection becomes established: the peer's <SYN,ACK>
is taken and its own SYN acknowledged (RFC 9293 §3.5 Figure 6, §3.10.7.2,
§3.10.7.3). The passive side's <SYN,ACK> leaves room for data
(`noSendRoom`, `hroomB`): one that leaves none may be answered with a reset.
Its ACK field is the peer's ISN + 1 (`hackB`): RCV.NXT, which a segment
taken in FIN-WAIT-1 before the passive side's SYN is acknowledged would
move (§3.10.7.4). -/
theorem active_established
    {SecretA : Type} {cfgOfA : SecretA → LocalConfig} {secA : SecretA} {netA : Network} {tolA : Nat}
    {aA : Agreed} {ra : Nat → Event}
    {SecretB : Type} {cfgOfB : SecretB → LocalConfig} {secB : SecretB} {netB : Network} {tolB : Nat}
    {aB : Agreed} {rb : Nat → Event}
    (hva : ∀ n, ValidTrace cfgOfA secA netA tolA aA (pre ra n))
    (hvb : ∀ n, ValidTrace cfgOfB secB netB tolB aB (pre rb n))
    (hpass : ∀ n, !(ourSyns (pre rb n)).any (·.isInitialSyn) = true)
    (hlocA : netA.localGroup = false) (hlocB : netB.localGroup = false)
    (hab : Carries ra rb) (hba : Carries rb ra)
    (htimeB : ∀ t, ∃ n, t ≤ (rb n).time) (hrepB : RepliesSent aB rb)
    (hroomA : ∀ m x, ra m = .sent x → x.seg.header.flags.syn = true → noSendRoom true x.seg = false)
    (hroomB : ∀ m z, rb m = .sent z → z.seg.header.flags.syn = true → noSendRoom true z.seg = false)
    (hackB : ∀ m z, rb m = .sent z → z.seg.header.flags.syn = true →
      ∀ ps, peerSyn (pre rb m) = some ps → z.seg.header.ack = ps.seg.header.seq + 1)
    (hechoA : ∀ i y, ra i = .received y → (cfgOfA secA).checkSynSentTsEcho = true →
      synSentUnsentEcho (cfgOfA secA) (pre ra i) y = false)
    (i0 : Nat) (x0 : Tx) (hx0 : ra i0 = .sent x0) (hsyn0 : x0.seg.isInitialSyn = true) :
    ∃ n, established aA (pre ra n) = true := by
  have hsyn0' : x0.seg.header.flags.syn = true := by
    simp only [Segment.isInitialSyn, Bool.and_eq_true] at hsyn0; exact hsyn0.1
  -- Every SYN segment of the active side carries its ISS, `sA`.
  have hissA : ∀ m x, ra m = .sent x → x.seg.header.flags.syn = true → x.seg.header.seq = x0.seg.header.seq :=
    fun m x hm hs => syn_seq_eq hva m i0 x x0 hm hx0 hs hsyn0'
  -- Every SYN segment of the passive side acknowledges `sA`, and arrived after `ra` sent its SYN.
  have hsynB : ∀ m z, rb m = .sent z → z.seg.header.flags.syn = true →
      z.seg.header.flags.ack = true ∧ z.seg.header.flags.rst = false ∧
        z.seg.header.ack = x0.seg.header.seq + 1 ∧
        ∃ i_s xs, ra i_s = .sent xs ∧ xs.seg.header.flags.syn = true ∧ xs.t < z.t := by
    intro m z hz hs
    obtain ⟨hack, hrst, hpsS, -⟩ := passive_syn_seg hvb hpass m z hz hs
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hpsS
    have hak := hackB m z hz hs ps hps
    obtain ⟨hmem, hpsyn, _⟩ := peerSyn_mem hps
    obtain ⟨j, hjlt, hj⟩ := mem_rxs_pre.1 hmem
    obtain ⟨i_s, xs, hi_s, _, hseg, _, _, _, hlt_xs⟩ := hab.taken j ps hj
    have hle_jz : ps.t ≤ z.t := by
      have hm := time_mono hvb (Nat.le_of_lt hjlt)
      rw [hj, hz] at hm; exact hm
    rw [hseg] at hpsyn hak
    exact ⟨hack, hrst, by rw [hak, hissA i_s xs hi_s hpsyn],
      i_s, xs, hi_s, hpsyn, Nat.lt_of_lt_of_le hlt_xs hle_jz⟩
  -- Helper: any segment `ra` receives at `i` matching a SYN segment `z` sent by `rb` with `z.t < y.t`
  -- arrives strictly after `ra` has already sent a SYN.
  have hsyns_before : ∀ m z i y, rb m = .sent z → z.seg.header.flags.syn = true →
      ra i = .received y → z.t < y.t → (ourSyns (pre ra i)).isEmpty = false := by
    intro m z i y hm hzsyn hi hlt_zy
    obtain ⟨_, _, _, i_s, xs, hi_s, hxsyn, hlt_xz⟩ := hsynB m z hm hzsyn
    have hlt_xy : xs.t < y.t := Nat.lt_trans hlt_xz hlt_zy
    have hlt_i : i_s < i := by
      by_contra hge
      have hle := time_mono hva (show i ≤ i_s by omega)
      rw [hi, hi_s] at hle
      exact absurd hlt_xy (Nat.not_lt.mpr hle)
    have hmem_tx : xs ∈ txs (pre ra i) := mem_txs_pre.2 ⟨i_s, hlt_i, hi_s⟩
    have hmem_syn : xs.seg ∈ ourSyns (pre ra i) := by
      simp only [ourSyns, List.mem_filter, List.mem_map]
      exact ⟨⟨xs, hmem_tx, rfl⟩, hxsyn⟩
    cases ho : ourSyns (pre ra i) with
    | nil => rw [ho] at hmem_syn; cases hmem_syn
    | cons _ _ => rfl
  -- Some segment is processed by the active side.
  have hex : ∃ i y, ra i = .received y ∧ y.d.action = .process := by
    by_contra hno
    have hnp_all : ∀ n, NoProcessed ra n := fun _ m _ y hy hp => hno ⟨m, y, hy, hp⟩
    -- While `ra` never processes any segment, every owed `.rst o` on `ra` comes from an ACK segment.
    have howed_rst_ack : ∀ n o, Reply.rst o ∈ owedReplies aA (pre ra n) → o.header.flags.ack = true := by
      intro n
      induction n with
      | zero => intro _ hm; cases hm
      | succ n ih =>
        intro o hm
        rw [pre_succ, owedReplies_append] at hm
        cases hr : ra n with
        | received y =>
          rw [hr] at hm; simp only [owedStep] at hm
          split at hm
          · cases hm
          · cases hd : demandedReply aA (pre ra n) y with
            | none => rw [hd] at hm; exact ih o (mem_settleOwed_rst hm)
            | some q =>
              rw [hd] at hm
              dsimp only at hm
              have hmem_or : Reply.rst o ∈ owedReplies aA (pre ra n) ∨ q = .rst o := by
                split at hm
                · simp only [List.mem_singleton] at hm; exact .inr hm.symm
                · simp only [List.mem_append, List.mem_singleton] at hm
                  rcases hm with h1 | h2
                  · exact .inl (mem_settleOwed_rst h1)
                  · exact .inr h2.symm
              rcases hmem_or with h1 | rfl
              · exact ih o h1
              · have hact_rst : (y.d.action = .replyRst ∨ y.d.action = .rstClose) ∧ o = y.seg := by
                  unfold demandedReply at hd
                  cases ha : y.d.action with
                  | replyRst => rw [ha] at hd; simp at hd; exact ⟨.inl rfl, hd.symm⟩
                  | rstClose => rw [ha] at hd; simp at hd; exact ⟨.inr rfl, hd.symm⟩
                  | process => exact absurd ha (hnp_all (n + 1) n (by omega) y hr)
                  | _ => rw [ha] at hd; simp at hd
                obtain ⟨hact_rst, rfl⟩ := hact_rst
                have hrecv := recvOk_at hva n y hr
                have hact := hrecv.2.2.2.2.2.2.2.1
                split at hact
                · rcases hact_rst with h1 | h1 <;> (rw [h1] at hact; cases hact)
                · unfold ActionOk at hact
                  rw [phase_noProcessed (hnp_all n)] at hact
                  cases hack_y : y.seg.header.flags.ack with
                  | true => rfl
                  | false =>
                    exfalso
                    cases hemp : (ourSyns (pre ra n)).isEmpty with
                    | true =>
                      simp only [hemp, ↓reduceIte, bne_self_eq_false, Bool.false_and,
                        Bool.false_eq_true, hack_y] at hact
                      split_ifs at hact <;> first
                        | (obtain ⟨m', z', hz', _, hseg', _⟩ := hba.taken n y hr
                           have hzs : z'.seg.header.flags.syn = true := by rw [← hseg']; assumption
                           have hza := (hsynB m' z' hz' hzs).1
                           rw [← hseg', hack_y] at hza; cases hza)
                        | (rcases hact_rst with h1 | h1 <;> (rw [h1] at hact; cases hact))
                    | false =>
                      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hact
                      split at hact
                      · rcases hact_rst with h1 | h1 <;> (rw [h1] at hact; cases hact)
                      · simp only [hack_y, Bool.false_eq_true, false_and, and_false, ↓reduceIte] at hact
                        -- A <SYN> without ACK never reaches `ra`: every SYN of `rb` carries an ACK.
                        split_ifs at hact <;> first
                          | (obtain ⟨m', z', hz', _, hseg', _⟩ := hba.taken n y hr
                             have hzs : z'.seg.header.flags.syn = true := by rw [← hseg']; assumption
                             have hza := (hsynB m' z' hz' hzs).1
                             rw [← hseg', hack_y] at hza; cases hza)
                          | (rcases hact_rst with h1 | h1 <;> (rw [h1] at hact; cases hact))
        | sent x =>
          rw [hr] at hm; simp only [owedStep] at hm
          have hsub : ∀ (l l' : List Reply), removeAnsweredRst x.seg l = some l' →
              ∀ r', r' ∈ l' → r' ∈ l := by
            intro l
            induction l with
            | nil => intro _ h; cases h
            | cons u v ihv =>
              intro l' h r' hr'
              cases u with
              | rst orig =>
                simp only [removeAnsweredRst] at h
                split at h
                · cases h; exact List.mem_cons_of_mem _ hr'
                · simp only [Option.map_eq_some_iff] at h
                  obtain ⟨w, hw, rfl⟩ := h
                  rcases List.mem_cons.mp hr' with rfl | h2
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ihv w hw r' h2)
              | ack _ | ackData | synAck =>
                simp only [removeAnsweredRst, Option.map_eq_some_iff] at h
                obtain ⟨w, hw, rfl⟩ := h
                rcases List.mem_cons.mp hr' with rfl | h2
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ihv w hw r' h2)
          have hpop : ∀ (l : List Reply) (r' : Reply),
              r' ∈ (match l with
                | [] => []
                | r :: rest => if r.isAck then rest.filter (fun (q : Reply) => !q.isAck) else rest) →
              r' ∈ l := by
            intro l r' hr'
            cases l with
            | nil => cases hr'
            | cons u v =>
              dsimp only at hr'
              split at hr'
              · exact List.mem_cons_of_mem _ (List.mem_of_mem_filter hr')
              · exact List.mem_cons_of_mem _ hr'
          have hmem_pre : Reply.rst o ∈ owedReplies aA (pre ra n) := by
            split at hm
            · cases hrm : removeAnsweredRst x.seg (owedReplies aA (pre ra n)) with
              | some o' => rw [hrm] at hm; exact hsub _ _ hrm _ hm
              | none => rw [hrm] at hm; exact hpop _ _ hm
            · cases hq : owedReplies aA (pre ra n) with
              | nil => simp [hq] at hm
              | cons hd rest =>
                rw [hq] at hm
                exact List.mem_cons_of_mem _ (List.mem_of_mem_filter hm)
          exact ih o hmem_pre
        | closed _ _ => rw [hr] at hm; simp [owedStep] at hm
        | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
        | pathProbeRequested _ _ _ | closeRequested _ => rw [hr] at hm; exact ih o hm
    -- Hence `ra` never sends any segment with `ACK` set.
    have hno_ack_a : ∀ i x, ra i = .sent x → x.seg.header.flags.ack = false := by
      intro i x hi
      have hs := (sendOk_at hva i x hi).2.1
      unfold SendRules at hs
      have hsy := synced_noProcessed (a := aA) (hnp_all i)
      cases hrst : x.seg.header.flags.rst with
      | false =>
        have hsyn : x.seg.header.flags.syn = true := by
          cases h : x.seg.header.flags.syn with
          | true => rfl
          | false => have := (hs.2.2.2.2.2.2.1 h hrst).1; rw [hsy] at this; cases this
        cases hack : x.seg.header.flags.ack with
        | false => rfl
        | true =>
          have := (hs.2.2.2.2.2.1 hsyn hack).1
          rw [peerSyn_none (hnp_all i)] at this; cases this
      | true =>
        have h3 := hs.2.2.1
        cases ho : owedReplies aA (pre ra i) with
        | nil =>
          rw [ho] at h3
          have := (h3 hrst).1
          simp [abortMayRst, hsy] at this
        | cons q rest =>
          rw [ho] at h3
          have horig : ∃ o, Reply.rst o ∈ owedReplies aA (pre ra i) ∧ RstFormOk o x.seg := by
            rcases h3 with hq | ⟨_, hany⟩ | ⟨_, hab, _⟩
            · cases q with
              | ack _ | ackData | synAck => simp [ReplyOk, hrst] at hq
              | rst o => exact ⟨o, by rw [ho]; exact List.mem_cons_self, hq⟩
            · obtain ⟨q', hq'm, hq'⟩ := List.any_eq_true.mp hany
              cases q' with
              | rst o => exact ⟨o, by rw [ho]; exact hq'm, of_decide_eq_true hq'⟩
              | ack _ | ackData | synAck => cases hq'
            · simp [abortMayRst, hsy] at hab
          obtain ⟨o, hom, hrf⟩ := horig
          have hoack := howed_rst_ack i o hom
          have hrf2 := hrf.2.2.2.2.2.2.2
          simp only [hoack, ↓reduceIte] at hrf2
          exact hrf2.1
    have hno_ack_b : ∀ j y, rb j = .received y → y.seg.header.flags.ack = false := by
      intro j y hj
      obtain ⟨i, x, hi, _, hseg, _, _, _, _⟩ := hab.taken j y hj
      rw [hseg]; exact hno_ack_a i x hi
    -- `ra` sent an initial `<SYN>` `x0`, which `rb` receives; let `j0` be the first initial `<SYN>` `rb` takes.
    have hx0_nrst : x0.seg.header.flags.rst = false := by
      cases h : x0.seg.header.flags.rst with
      | false => rfl
      | true => rw [rst_no_syn hva i0 x0 hx0 h] at hsyn0'; cases hsyn0'
    have hrb : ∃ j y, rb j = .received y ∧ y.seg.isInitialSyn = true ∧ y.seg.header.flags.rst = false := by
      obtain ⟨j, y, hj, _, hseg, _⟩ := hab.fair i0 x0 hx0
      exact ⟨j, y, hj, by rw [hseg]; exact hsyn0, by rw [hseg]; exact hx0_nrst⟩
    classical
    let j0 := Nat.find hrb
    obtain ⟨y0, hy0, hinit0, hrst0⟩ := Nat.find_spec hrb
    have hfirst : ∀ m < j0, ∀ y, rb m = .received y →
        ¬(y.seg.isInitialSyn = true ∧ y.seg.header.flags.rst = false) :=
      fun m hm y hy h => Nat.find_min hrb hm ⟨y, hy, h.1, h.2⟩
    obtain ⟨i0', xs0, hi0', _, hseg0, hb1, hb2, hb3, _⟩ := hab.taken j0 y0 hy0
    have hy0_syn : xs0.seg.header.flags.syn = true := by
      rw [← hseg0]; simp only [Segment.isInitialSyn, Bool.and_eq_true] at hinit0; exact hinit0.1
    have hroom0 : noSendRoom (tsUsedWith y0.d.timestampOffer y0.seg) y0.seg = false := by
      rw [hseg0]; exact noSendRoom_false_of_true _ _ (hroomA i0' xs0 hi0' hy0_syn)
    obtain ⟨_, howed⟩ := passive_first hvb hpass hlocB j0 (fun m _ => hno_ack_b m) hfirst y0 hy0 hinit0 hrst0 hroom0 ⟨hb1, hb2, hb3⟩
    -- The passive side sends the `<SYN,ACK>` it owes.
    obtain ⟨k, z, _, hz, hzr⟩ : ∃ k z, j0 + 1 ≤ k ∧ rb k = .sent z ∧ ReplyOk aB (pre rb k) z.seg .synAck := by
      rcases owed_answered hvb htimeB hrepB 0 (j0 + 1) [] .synAck [] (Nat.le_refl _) (by simpa using howed) with
        h | ⟨q0, hs, k, z, q', hk, hz, hr, hcov⟩
      · exact h
      · rcases hs with rfl | ⟨_, _, j, y, _, hj, hen⟩
        · rcases hcov with rfl | hc
          · exact ⟨k, z, hk, hz, hr⟩
          · have h := coalesces_isAck hc
            cases h
        · have hack := entersEstablished_ack hen
          rw [hno_ack_b j y hj] at hack
          cases hack
    have hzsyn : z.seg.header.flags.syn = true := hzr.1
    -- The active side takes it strictly after its own `<SYN>`.
    obtain ⟨i1, y1, hi1, _, hy1seg, hlt_zy1⟩ := hba.fair k z hz
    obtain ⟨_, _, _, _, _, hf1, hf2, hf3, _⟩ := hba.taken i1 y1 hi1
    have hsyns1 := hsyns_before k z i1 y1 hz hzsyn hi1 hlt_zy1
    obtain ⟨hack, hrst, hak, _⟩ := hsynB k z hz hzsyn
    have hroom1 := noSendRoom_false_of_true (tsUsedWith (ourTsOffered (pre ra i1)) z.seg) _ (hroomB k z hz hzsyn)
    rw [← hy1seg] at hzsyn hack hrst hak hroom1
    exact hno ⟨i1, y1, hi1, (active_step hva (hnp_all i1) hlocA hsyns1 y1 hi1 ⟨hf1, hf2, hf3⟩ hroom1 (hechoA i1 y1 hi1) hzsyn hack hrst _ hissA hak).1⟩
  -- The first segment `ra` processes establishes the connection.
  classical
  let istar := Nat.find hex
  obtain ⟨ys, hys, hproc⟩ := Nat.find_spec hex
  have hnp : NoProcessed ra istar := fun m hm y hy hp => Nat.find_min hex hm ⟨y, hy, hp⟩
  obtain ⟨m, zs, hzs, _, hseg, hs1, hs2, hs3, hlt_zys⟩ := hba.taken istar ys hys
  have hsyn := processed_syn hva hnp ys hys hproc
  have hsyn' : zs.seg.header.flags.syn = true := by rw [← hseg]; exact hsyn
  have hsyns_star := hsyns_before m zs istar ys hzs hsyn' hys hlt_zys
  obtain ⟨hack, hrst, hak, _⟩ := hsynB m zs hzs hsyn'
  have hroom := noSendRoom_false_of_true (tsUsedWith (ourTsOffered (pre ra istar)) zs.seg) _ (hroomB m zs hzs hsyn')
  rw [← hseg] at hack hrst hak hroom
  exact ⟨istar + 1, (active_step hva hnp hlocA hsyns_star ys hys ⟨hs1, hs2, hs3⟩ hroom (hechoA istar ys hys) hsyn hack hrst _ hissA hak).2⟩

end TcpProtoSpec.Handshake
