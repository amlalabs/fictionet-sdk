import TcpLayerTopCloseArriveReopenRfc

/-! # Pure `TcpProtoSpec` & `HostForm` RFC lemmas for non-reopen `TIME-WAIT` arrivals

Zero Aeneas/Rust dependence. Provides:
* `SentAcksBounded` + `inWindowOk_of_sentAcksBounded`, `effectiveRcvWnd_eq_of_sentAcksBounded`,
  `sentAcksBounded_snoc_received_stay`, `sentAcksBounded_snoc_received_advance` (reusable across
  all synchronized arrival paths: `TimeWait`, `Closing`, `LastAck`, `OpenFin`).
* Pure protocol state preservation across non-reopen `TIME-WAIT` arrivals (`p' = p ++ [.received x]`),
  including `receiveState`, `needsAck = false`, `rcvdData`, `recvOctets`/`peerOctets`/`acceptedBytes`,
  `sndState`, `dupAcks`/`inRecovery`/`lossEpisode`/`congestionNow`, `ourSyns`/`peerSyn`/`peerSyns`/`crossingSyns`,
  `eceOn`/`cwrPending`/`ectEver`/`ecnMayMark`/`reducedThisWindow`, `owedReplies`, `ended`, `timeWait`/`closing`/`lastAck`/`ourFinAcked`.
* `validTraceUntimed_snoc_tw`, `endpoint_snoc_tw_stay`, and `endpoint_snoc_tw_reset` (2-event
  `[.received x m, .report x.t .aborted]` burst for exact-seq `<RST>`).
* `hostReads_snoc_conn_received` (single `.received x m` event) and `ack_and_fin_snoc_tw_stay` /
  `ack_and_fin_snoc_tw_reset`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopCloseUserRfc TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveReopenRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

/-! ## Section 1: `SentAcksBounded` (`InWindowOk`, `effectiveRcvWnd`, and preservation) -/

/-- Every unconsumed previously announced `<ACK>` window in `sentAcks a p` lies
within `[rcvNxt, rcvNxt + rcvWnd)`. -/
def SentAcksBounded (a : Agreed) (p : List Event) (rcvNxt : UInt32) (rcvWnd : Nat) : Prop :=
  ∀ sa ∈ sentAcks a p, ∀ w, remainingWindow rcvNxt sa = some w →
    w.1 = rcvNxt ∧ w.2 ≤ rcvWnd

private theorem lt32_iff_sub_pos_lt (a b : UInt32) :
    lt32 a b = true ↔ 0 < (b - a).toNat ∧ (b - a).toNat < 2 ^ 31 := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp [Bool.and_eq_true, decide_eq_true_eq]

private theorem le32_iff_sub_lt (a b : UInt32) :
    le32 a b = true ↔ (b - a).toNat < 2 ^ 31 := by
  unfold le32
  by_cases heq : a = b
  · subst heq; simp [UInt32.sub_self]
  · have hbf : (a == b) = false := beq_eq_false_iff_ne.mpr heq
    rw [hbf, Bool.false_or, lt32_iff_sub_pos_lt]
    constructor
    · exact And.right
    · intro hlt
      refine ⟨?_, hlt⟩
      by_contra h0
      have hz : (0 : UInt32).toBitVec.toNat = 0 := by decide
      have hba : b - a = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        have : (b - a).toBitVec.toNat = (b - a).toNat := rfl
        omega))
      exact heq (by calc a = 0 + a := (UInt32.zero_add a).symm
        _ = (b - a) + a := by rw [hba]
        _ = b := UInt32.sub_add_cancel b a)

private theorem le32_refl (a : UInt32) : le32 a a = true := by
  unfold le32; simp

private theorem lt32_irrefl (a : UInt32) : lt32 a a = false := by
  cases h : lt32 a a
  · rfl
  · exfalso
    have := (lt32_iff_sub_pos_lt a a).mp h
    simp [UInt32.sub_self] at this

private theorem inRange32_mono_wnd {n : UInt32} {w1 w2 : Nat} {x : UInt32}
    (hle : w1 ≤ w2) (h : inRange32 n w1 x = true) : inRange32 n w2 x = true := by
  unfold inRange32 at h ⊢
  cases hd : SerialArithmetic.distance SerialArithmetic.tcpBits n.toNat x.toNat with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Option.any_some, decide_eq_true_eq] at h ⊢
    omega

theorem acceptable_mono_wnd {n : UInt32} {w1 w2 : Nat} {s : Segment}
    (hle : w1 ≤ w2) (hacc : acceptable n w1 s = true) : acceptable n w2 s = true := by
  unfold acceptable at hacc ⊢
  by_cases hl : s.segLen = 0
  · simp only [hl, ↓reduceIte] at hacc ⊢
    by_cases hw1 : w1 = 0
    · simp only [hw1, ↓reduceIte] at hacc
      have hseq : s.header.seq = n := beq_iff_eq.mp hacc
      by_cases hw2 : w2 = 0
      · simp only [hw2, ↓reduceIte, hseq, beq_self_eq_true]
      · simp only [hw2, ↓reduceIte, hseq]
        unfold inRange32
        have hlt : n.toNat < 4294967296 := n.toBitVec.isLt
        have h0 : SerialArithmetic.distance SerialArithmetic.tcpBits n.toNat n.toNat = some 0 := by
          unfold SerialArithmetic.distance SerialArithmetic.Valid SerialArithmetic.modulus
          simp [SerialArithmetic.tcpBits, hlt]
        rw [h0]; simp only [Option.any_some, decide_eq_true_eq]; omega
    · have hw2 : w2 ≠ 0 := by omega
      simp only [hw1, hw2, ↓reduceIte] at hacc ⊢
      exact inRange32_mono_wnd hle hacc
  · simp only [hl, ↓reduceIte] at hacc ⊢
    by_cases hw1 : w1 = 0
    · simp [hw1] at hacc
    · have hw2 : w2 ≠ 0 := by omega
      simp only [hw1, hw2, ↓reduceIte] at hacc ⊢
      simp only [Bool.or_eq_true] at hacc ⊢
      exact hacc.imp (inRange32_mono_wnd hle) (inRange32_mono_wnd hle)

theorem inWindowOk_of_sentAcksBounded {a : Agreed} {p : List Event}
    {rcvNxt : UInt32} {rcvWnd : Nat} {s : Segment}
    (hb : SentAcksBounded a p rcvNxt rcvWnd) :
    InWindowOk { rcvNxt := rcvNxt, rcvWnd := rcvWnd, sentAcks := sentAcks a p }
      s (acceptable rcvNxt rcvWnd s) := by
  unfold InWindowOk
  constructor
  · intro h; exact Or.inl h
  · rintro (h | ⟨sa, hsa, w, hrem, hacc⟩)
    · exact h
    · obtain ⟨hw1, hw2⟩ := hb sa hsa w hrem
      rw [hw1] at hacc
      exact acceptable_mono_wnd hw2 hacc

theorem effectiveRcvWnd_eq_of_sentAcksBounded {a : Agreed} {p : List Event} {x : Rx}
    (hb : SentAcksBounded a p x.d.rcvNxt x.d.rcvWnd) :
    effectiveRcvWnd a p x = x.d.rcvWnd := by
  unfold effectiveRcvWnd
  suffices ∀ (ws : List (UInt32 × Nat)) (acc : Nat),
      acc = x.d.rcvWnd →
      (∀ sa ∈ ws, ∀ w, remainingWindow x.d.rcvNxt sa = some w → w.1 = x.d.rcvNxt ∧ w.2 ≤ x.d.rcvWnd) →
      ws.foldl (fun w sa =>
        match remainingWindow x.d.rcvNxt sa with
        | some r => if r.1 == x.d.rcvNxt then max w r.2 else w
        | none => w) acc = x.d.rcvWnd by
    exact this (sentAcks a p) x.d.rcvWnd rfl hb
  intro ws
  induction ws with
  | nil => intro acc hacc _; exact hacc
  | cons sa rest ih =>
    intro acc hacc hws
    rw [List.foldl_cons]
    apply ih _ _ (fun sa' h' => hws sa' (List.mem_cons_of_mem _ h'))
    cases hrem : remainingWindow x.d.rcvNxt sa with
    | none => exact hacc
    | some r =>
      obtain ⟨hr1, hr2⟩ := hws sa (List.mem_cons_self ..) r hrem
      simp [hr1, hacc, Nat.max_eq_left hr2]

private theorem withPrefix_snoc_tw (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  have haux : ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
    intro acc xs; induction xs generalizing acc with
    | nil => simp [withPrefixAux]
    | cons u v ihv =>
      simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
        List.singleton_append, List.nil_append]
  simpa [withPrefix] using haux [] p

theorem sentAcks_snoc_received (a : Agreed) (p : List Event) (r : Rx) :
    sentAcks a (p ++ [.received r]) =
      if (peerSyn p).isSome then (sentAcks a p).filterMap (remainingWindow r.d.rcvNxt)
      else sentAcks a p := by
  unfold sentAcks
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sentAcksBounded_snoc_received_stay {a : Agreed} {p : List Event} {r : Rx}
    {rcvNxt : UInt32} {rcvWnd rcvWnd' : Nat}
    (hb : SentAcksBounded a p rcvNxt rcvWnd)
    (hrn : r.d.rcvNxt = rcvNxt) (hle : rcvWnd ≤ rcvWnd') :
    SentAcksBounded a (p ++ [.received r]) rcvNxt rcvWnd' := by
  intro sa hsa w hrem
  rw [sentAcks_snoc_received] at hsa
  split at hsa
  · obtain ⟨sa0, hsa0, hrem0⟩ := List.mem_filterMap.mp hsa
    rw [hrn] at hrem0
    obtain ⟨h1, h2⟩ := hb sa0 hsa0 sa hrem0
    unfold remainingWindow at hrem
    rw [h1, le32_refl, UInt32.sub_self] at hrem
    simp only [↓reduceIte, UInt32.toNat_zero, Nat.sub_zero] at hrem
    split at hrem
    · obtain rfl := Option.some.inj hrem
      exact ⟨rfl, le_trans h2 hle⟩
    · cases hrem
  · obtain ⟨h1, h2⟩ := hb sa hsa w hrem
    exact ⟨h1, le_trans h2 hle⟩

theorem sentAcksBounded_snoc_received_advance {a : Agreed} {p : List Event} {r : Rx}
    {rcvNxt : UInt32} {rcvWnd d rcvWnd' : Nat}
    (hb : SentAcksBounded a p rcvNxt rcvWnd)
    (hps : (peerSyn p).isSome = true)
    (hrn : r.d.rcvNxt = rcvNxt)
    (hd_le : d ≤ rcvWnd) (hw_lim : rcvWnd ≤ 1073741824)
    (hle : rcvWnd - d ≤ rcvWnd') :
    SentAcksBounded a (p ++ [.received r]) (rcvNxt + UInt32.ofNat d) rcvWnd' := by
  intro sa hsa w hrem
  rw [sentAcks_snoc_received, hps] at hsa
  simp only [↓reduceIte] at hsa
  obtain ⟨sa0, hsa0, hrem0⟩ := List.mem_filterMap.mp hsa
  rw [hrn] at hrem0
  obtain ⟨h1, h2⟩ := hb sa0 hsa0 sa hrem0
  have hsub_eq : (rcvNxt + UInt32.ofNat d - rcvNxt).toNat = d := by
    have h1' : rcvNxt + UInt32.ofNat d - rcvNxt = UInt32.ofNat d := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
      have := rcvNxt.toBitVec.isLt; have := (UInt32.ofNat d).toBitVec.isLt; omega
    rw [h1', UInt32.toNat_ofNat_of_lt' (by change d < 2 ^ 32; omega)]
  have hle32 : le32 rcvNxt (rcvNxt + UInt32.ofNat d) = true := by
    rw [le32_iff_sub_lt, hsub_eq]; omega
  unfold remainingWindow at hrem
  rw [h1, hle32, hsub_eq] at hrem
  simp only [↓reduceIte] at hrem
  split at hrem
  · obtain rfl := Option.some.inj hrem
    exact ⟨rfl, by omega⟩
  · cases hrem

/-! ## Section 2: Protocol state preservation on non-reopen `TIME-WAIT` arrivals -/

theorem receiveState_snoc_tw {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) :
    receiveState a (p ++ [.received x]) = some rs := by
  cases rs with
  | mk rn rq rf rfd =>
    simp only at hdone hq
    subst hdone
    unfold receiveState at hrs ⊢
    rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil, hrs]
    unfold receiveStep receiveArrival
    have hf : rf.filter (fun _ => true) = rf := by cases rf <;> rfl
    cases ht : x.taken <;> simp [ht, hq, hf]

theorem needsAck_tw_false {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) :
    needsAck a p x = false := by
  unfold needsAck receiveArrival
  rw [hrs]
  cases ht : x.taken
  · rfl
  · simp [ht, hdone, lt32_irrefl]

theorem rcvdData_snoc_tw {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) :
    rcvdData a (p ++ [.received x]) = rcvdData a p := by
  unfold rcvdData
  rw [withPrefix_snoc_tw, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hrs, receiveState_snoc_tw hrs hdone hq]
  dsimp only
  rw [hdone, UInt32.sub_self]
  simp

theorem recvOctets_snoc_tw_stream {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued) :
    (recvOctets a (p ++ [.received x])).stream = (recvOctets a p).stream := by
  unfold recvOctets
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold recvOctetStep
  rw [receiveState_snoc_tw hrs hdone hq, hrs]
  simp [hdone, UInt32.sub_self]

theorem recvOctets_snoc_tw_held_lookup {a : Agreed} {p : List Event} {rs : ReceiveState} {x : Rx}
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) (hq : x.d.queued = rs.queued)
    {y : UInt32} (hmem : rs.queued.contains y = true) :
    (recvOctets a (p ++ [.received x])).held.lookup y = (recvOctets a p).held.lookup y := by
  unfold recvOctets
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold recvOctetStep
  rw [receiveState_snoc_tw hrs hdone hq, hrs]
  simp only [Option.getD_some, hdone, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]
  suffices ∀ (xs : List (UInt32 × UInt8)),
      (xs.filter (fun h => rs.queued.contains h.1)).lookup y = xs.lookup y from this _
  intro xs; induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hky : y = k
    · subst hky
      simp only [List.filter_cons, hmem, ↓reduceIte, List.lookup_cons, beq_self_eq_true]
    · have hbeq : (y == k) = false := beq_eq_false_iff_ne.mpr hky
      cases hck : rs.queued.contains k <;>
        simp only [List.filter_cons, hck, ↓reduceIte, Bool.false_eq_true, List.lookup_cons, hbeq, ih]

theorem acceptedBytes_snoc_sub {a : Agreed} {p : List Event} {x : Rx}
    {pair : Nat × UInt8} (h : pair ∈ acceptedBytes a p) :
    pair ∈ acceptedBytes a (p ++ [.received x]) := by
  unfold acceptedBytes at h ⊢
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  exact List.mem_append_left _ h

theorem sndState_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    let st := sndState a p
    let st' := sndState a (p ++ [.received x])
    st'.iss = st.iss ∧ st'.una = st.una ∧ st'.nxt = st.nxt ∧ st'.synAcked = st.synAcked ∧
    st'.maxWnd =
      if x.d.action == .process && x.seg.header.flags.ack then
        max st.maxWnd (peerWindow x.seg (sndShiftNow a p))
      else st.maxWnd := by
  have hstep : sndState a (p ++ [.received x]) = sndStep a (sndState a p) (p, .received x) := by
    unfold sndState; rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [hstep]
  set st := sndState a p
  have hno_adv : ∀ ak, (lt32 st.una ak && le32 ak st.nxt) = false := fun ak => by
    rw [huna_nxt]
    cases h1 : lt32 st.nxt ak
    · rfl
    · cases h2 : le32 ak st.nxt
      · rfl
      · exfalso
        have hlt := (lt32_iff_sub_pos_lt st.nxt ak).mp h1
        have hle := (le32_iff_sub_lt ak st.nxt).mp h2
        have hsum : (ak - st.nxt) + (st.nxt - ak) = 0 := by
          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          simp only [UInt32.toBitVec_add, UInt32.toBitVec_sub, BitVec.toNat_add, BitVec.toNat_sub]
          have h0 : (0 : UInt32).toBitVec.toNat = 0 := by decide
          rw [h0]
          have := ak.toBitVec.isLt; have := st.nxt.toBitVec.isLt; omega
        have htn := congrArg UInt32.toNat hsum
        rw [UInt32.toNat_add] at htn
        change ((ak - st.nxt).toNat + (st.nxt - ak).toNat) % 2 ^ 32 = 0 at htn
        omega
  unfold sndStep
  by_cases hpa : (x.d.action == .process && x.seg.header.flags.ack) = true
  · simp only [hpa, hiss, Bool.true_and, ↓reduceIte, hno_adv, Bool.false_eq_true, Bool.and_false, Bool.or_false]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · have hpaf : (x.d.action == .process && x.seg.header.flags.ack) = false := by
      cases h0 : (x.d.action == .process && x.seg.header.flags.ack) <;> simp_all
    have h2f : (x.d.action == .process && x.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = false := by
      rcases hnsyn with hns | hnp
      · simp [hns]
      · have : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hnp
        simp [this]
    simp only [hpaf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h2f]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem acksNew_tw_false {a : Agreed} {p : List Event} {x : Rx}
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    acksNew a p x = false := by
  unfold acksNew
  have hst := sndState_snoc_tw hiss huna_nxt hnsyn
  rw [hst.2.1, lt32_irrefl]

theorem isDuplicateAck_tw_false {a : Agreed} {p : List Event} {x : Rx}
    (huna_nxt : (sndState a p).una = (sndState a p).nxt) :
    isDuplicateAck a p x = false := by
  unfold isDuplicateAck; simp [huna_nxt]

theorem repairs_tw_false {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    repairs a tr x = false := by
  unfold repairs
  have h := acksNew_tw_false hiss huna_nxt hnsyn
  cases (lossEpisode a tr).1 <;> simp [h]

private theorem prefixes_snoc_tw {M : Type} (tr : List (Entry M)) (e : Entry M) :
    prefixes (tr ++ [e]) = prefixes tr ++ [(tr, e)] :=
  TcpLayerUser.prefixes_snoc tr e

theorem dupAcks_snoc_tw {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    dupAcks a (tr ++ [.received x m]) = dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [acksNew_tw_false hiss huna_nxt hnsyn, isDuplicateAck_tw_false huna_nxt]

theorem inRecovery_snoc_tw {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    inRecovery a (tr ++ [.received x m]) = inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [acksNew_tw_false hiss huna_nxt hnsyn]

theorem lossEpisode_snoc_tw {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    lossEpisode a (tr ++ [.received x m]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [prefixes_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have han : acksNew a (proj tr) x = false := acksNew_tw_false hiss huna_nxt hnsyn
  cases h : (prefixes tr).foldl _ (none, none) with
  | mk ep pw =>
    dsimp only
    cases ep with
    | none =>
      cases pw with
      | none => rfl
      | some w => simp [han]
    | some e => simp [han]

theorem congestionNow_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    congestionNow (tr ++ [.received x m]) = congestionNow tr := by
  unfold congestionNow
  simp

theorem ourSyns_snoc_received_tw (p : List Event) (x : Rx) :
    ourSyns (p ++ [.received x]) = ourSyns p := by
  unfold ourSyns txs; rw [List.filterMap_append]; simp [Event.tx?]

theorem peerSyn_snoc_tw {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process) :
    peerSyn (p ++ [.received x]) = peerSyn p := by
  unfold peerSyn
  rw [show rxs (p ++ [.received x]) = rxs p ++ [x] by simp [rxs, List.filterMap_append, Event.rx?]]
  rw [List.find?_append]
  cases (rxs p).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | some _ => rfl
  | none =>
    rcases hnsyn with h | h
    · simp [h]
    · have : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr h
      simp [this]

theorem peerSyns_snoc_tw {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hncsa : crossingSynAck p x = false) :
    peerSyns (p ++ [.received x]) = peerSyns p := by
  unfold peerSyns
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have h1 : (rxs (p ++ [.received x])).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) =
      (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) := by
    rw [hrxs, List.find?_append]
    cases (rxs p).find? _ with
    | some _ => rfl
    | none =>
      rcases hnsyn with h | h
      · unfold Segment.isSyn at h
        have hni : x.seg.isInitialSyn = false := by unfold Segment.isInitialSyn; simp [h]
        simp [hni]
      · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr h
        simp [hbf]
  have h2 : (withPrefix (p ++ [.received x])).findSome? (fun pe =>
      match pe.2 with
      | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) =
      (withPrefix p).findSome? (fun pe =>
      match pe.2 with
      | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) := by
    rw [withPrefix_snoc_tw, List.findSome?_append]
    cases (withPrefix p).findSome? _ with
    | some _ => rfl
    | none =>
      rcases hnsyn with h | h
      · unfold Segment.isSyn at h
        have hnsa : x.seg.isSynAck = false := by unfold Segment.isSynAck; simp [h]
        simp only [List.findSome?_cons, List.findSome?_nil, hnsa, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rfl
      · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr h
        simp only [List.findSome?_cons, List.findSome?_nil, hbf, hncsa, Bool.false_or, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        rfl
  dsimp only
  rw [h1]
  exact congrArg (fun o => List.filterMap id
    [Option.map (fun x => x.seg) (List.find? (fun r => r.seg.isInitialSyn && r.d.action == .process) (rxs p)), o]) h2

theorem crossingSyns_snoc_tw {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process) :
    crossingSyns (p ++ [.received x]) = crossingSyns p := by
  unfold crossingSyns
  rw [ourSyns_snoc_received_tw,
    show rxs (p ++ [.received x]) = rxs p ++ [x] by simp [rxs, List.filterMap_append, Event.rx?],
    List.any_append]
  rcases hnsyn with h | h
  · unfold Segment.isSyn at h
    have hni : x.seg.isInitialSyn = false := by unfold Segment.isInitialSyn; simp [h]
    simp [hni]
  · have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr h
    simp [hbf]

theorem eceOn_snoc_received (p : List Event) (x : Rx) :
    eceOn (p ++ [.received x]) =
      if x.d.ceHonored then true
      else if x.seg.header.flags.cwr && x.d.action == .process then false
      else eceOn p := by
  unfold eceOn
  rw [show rxs (p ++ [.received x]) = rxs p ++ [x] by simp [rxs, List.filterMap_append, Event.rx?],
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A silent receive keeps the recorded timestamp and can only age its validity. -/
theorem timeWait_silent_timestamp {a : Agreed} {p : List Event} {x : Rx} {c : TsConn}
    (silent : x.d.action = .dropSilent) (read : tsState a p = some c)
    (allowed : InvalidateOk a p x)
    (past : c.st.tsRecentValid = false → tsIdleLimitMs < x.t - c.lastRecordMs) :
    ∃ after, tsState a (p ++ [.received x]) = some after ∧
      after.st.tsRecent = c.st.tsRecent ∧
      after.st.lastAckSent = c.st.lastAckSent ∧
      after.lastRecordMs = c.lastRecordMs ∧
      (after.st.tsRecentValid = false → tsIdleLimitMs < x.t - after.lastRecordMs) := by
  have append : tsState a (p ++ [.received x]) = (rxEffect a (some c) p x).2 := by
    unfold tsState at read ⊢
    rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil, read]
    rfl
  rw [append]
  have notProcess : (x.d.action == .process) = false := by rw [silent]; rfl
  unfold rxEffect
  simp only [notProcess, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases peer : (peerSyn p).isNone = true
  · simp only [peer, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, past⟩
  · simp only [peer, ↓reduceIte]
    cases stamps : tsOkNow a p
    · simp only [stamps, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, past⟩
    · simp only [stamps, ↓reduceIte]
      cases invalid : x.d.invalidate
      · simp only [invalid, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, rfl, past⟩
      · simp only [invalid, ↓reduceIte]
        refine ⟨_, rfl, rfl, rfl, rfl, fun _ => ?_⟩
        unfold InvalidateOk at allowed
        rw [read] at allowed
        by_cases enabled : (a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst) = true
        · simp only [enabled, ↓reduceIte] at allowed
          exact allowed.2 invalid
        · simp [enabled, invalid] at allowed

theorem cwrPending_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    cwrPending a (p ++ [.received x]) = cwrPending a p := by
  unfold cwrPending
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ectEver_snoc_received (p : List Event) (x : Rx) :
    ectEver (p ++ [.received x]) = ectEver p := by
  unfold ectEver txs; rw [List.filterMap_append]; simp [Event.tx?]

theorem ecnMayMark_snoc_tw {p : List Event} {x : Rx}
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hncsa : crossingSynAck p x = false) :
    ecnMayMark (p ++ [.received x]) = ecnMayMark p := by
  unfold ecnMayMark
  rw [show txs (p ++ [.received x]) = txs p by unfold txs; rw [List.filterMap_append]; simp [Event.tx?],
    peerSyns_snoc_tw hnsyn hncsa]

theorem ackedStreamOffset_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    ackedStreamOffset a (p ++ [.received x]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hst := sndState_snoc_tw hiss huna_nxt hnsyn
  have hstep : sndStep a (sndState a p) (p, .received x) = sndState a (p ++ [.received x]) := by
    unfold sndState; rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [hstep, hst.2.1, lt32_irrefl]
  simp

theorem sentNew_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    sentNew a (tr ++ [.received x m]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc_tw, List.map_append, List.sum_append]
  simp

theorem lastReductionOffset_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) :
    lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [prefixes_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem reducedThisWindow_snoc_tw {M : Type} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    reducedThisWindow a (tr ++ [.received x m]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_received, sentNew_snoc_received,
    show proj (tr ++ [.received x m]) = proj tr ++ [.received x] by simp [proj, List.filterMap_append, Entry.event?],
    ackedStreamOffset_snoc_tw hiss huna_nxt hnsyn]

theorem owedReplies_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (hph : phase a p = .synchronized) :
    owedReplies a (p ++ [.received x]) =
      match x.d.action with
      | .reset | .toListen | .reopen => []
      | .replyAck => owedReplies a p ++ [.ack x.d.rcvNxt]
      | .replyRst => owedReplies a p ++ [.rst x.seg]
      | .rstClose => [.rst x.seg]
      | .process => if x.d.verdict == .outsideWindow then owedReplies a p ++ [.ack x.d.rcvNxt] else owedReplies a p
      | .dropSilent => owedReplies a p := by
  unfold owedReplies
  rw [withPrefix_snoc_tw, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold TcpProtoSpec.owedStep demandedReply
  cases ha : x.d.action <;> simp [ha, hph]
  cases x.d.verdict <;> simp

theorem ended_snoc_tw_stay {p : List Event} {x : Rx}
    (hne : ended p = false)
    (hact : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process) :
    ended (p ++ [.received x]) = false := by
  unfold ended at hne ⊢
  rw [withPrefix_snoc_tw, List.any_append, hne]
  rcases hact with h | h | h <;> simp [h]

theorem ended_snoc_tw_reset {p : List Event} {x : Rx} (hact : x.d.action = .reset) :
    ended (p ++ [.received x]) = true := by
  unfold ended
  rw [withPrefix_snoc_tw, List.any_append]
  simp [hact]

theorem awaitingRstClose_snoc_tw {p : List Event} {x : Rx}
    (hact : x.d.action ≠ .rstClose) :
    awaitingRstClose (p ++ [.received x]) = false := by
  unfold awaitingRstClose lastRxTx
  rw [List.filter_append]
  have hbf : (x.d.action == .rstClose) = false := beq_eq_false_iff_ne.mpr hact
  simp only [List.filter_cons, List.filter_nil, ↓reduceIte]
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  simp [hbf]

theorem pendingAbort_snoc_tw (a : Agreed) (p : List Event) (x : Rx) :
    pendingAbort a (p ++ [.received x]) = false := by
  unfold pendingAbort
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

theorem state_snoc_tw {a : Agreed} {p : List Event} {x : Rx}
    (htw : timeWait a p = true)
    (hph : phase a p = .synchronized)
    (hiss : (sndState a p).iss.isSome = true)
    (huna_nxt : (sndState a p).una = (sndState a p).nxt)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process) :
    timeWait a (p ++ [.received x]) = true ∧
    closing a (p ++ [.received x]) = false ∧
    lastAck a (p ++ [.received x]) = false ∧
    ourFinAcked a (p ++ [.received x]) = true ∧
    established a (p ++ [.received x]) = established a p ∧
    phase a (p ++ [.received x]) = .synchronized := by
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h => by unfold Segment.isSyn at h; unfold Segment.isInitialSyn; simp [h]) id
  have hst := sndState_snoc_tw hiss huna_nxt hnsyn_i
  have htw0 := htw
  unfold timeWait at htw0
  simp only [Bool.and_eq_true] at htw0
  obtain ⟨⟨hac, hofa⟩, _⟩ := htw0
  have hofa' : ourFinAcked a (p ++ [.received x]) = true := by
    unfold ourFinAcked at hofa ⊢
    rw [ourFinSeq_snoc_received, hst.2.1]; exact hofa
  have htw' : timeWait a (p ++ [.received x]) = true :=
    timeWait_snoc_received_of_timeWait a p x htw hofa'
  have hac' : activeClose a (p ++ [.received x]) = true := by
    rw [activeClose_snoc_received]; exact hac
  have hest' : established a (p ++ [.received x]) = established a p := by
    unfold established; rw [hst.2.2.2.1, peerSyn_snoc_tw hnsyn]
  have hph' : phase a (p ++ [.received x]) = .synchronized := by
    unfold phase at hph ⊢
    rw [hest', peerSyn_snoc_tw hnsyn, ourFinSeq_snoc_received, ourSyns_snoc_received_tw]
    exact hph
  exact ⟨htw', by unfold closing; simp [hofa'], by unfold lastAck; simp [hac'], hofa', hest', hph'⟩

/-! ## Section 3: `ValidTraceUntimed`, `EndpointTraceUntimed`, and `NoPendingEndpointObligations` -/

private theorem acksSpent_snoc_received_tw (a : Agreed) (p : List Event) (r : Rx) :
    acksSpent a (p ++ [.received r]) = acksSpent a p := by
  unfold acksSpent; rw [withPrefix_snoc_tw, List.filter_append]; simp

private theorem txs_snoc_received_tw (p : List Event) (r : Rx) :
    txs (p ++ [.received r]) = txs p := by
  unfold txs; rw [List.filterMap_append]; simp [Event.tx?]

private theorem bytesSent_snoc_received_tw (p : List Event) (r : Rx) (t : Nat) :
    bytesSent (p ++ [.received r]) t = bytesSent p t := by
  unfold bytesSent; rw [txs_snoc_received_tw]

private theorem timesOk_snoc_tw (p : List Event) (e : Event)
    (hT : TimesOk p) (ht : ∀ ev ∈ p, ev.time ≤ e.time) :
    TimesOk (p ++ [e]) := by
  induction p with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨ht a (List.mem_cons_self ..), trivial⟩
    | cons b tl =>
      exact ⟨hT.1, ih hT.2 (fun ev hev => ht ev (List.mem_cons_of_mem _ hev))⟩

theorem agreedOk_snoc_nonProcess {v : IpVersion} {rShift : Nat} {p : List Event} {x : Rx} {a : Agreed}
    (hnp : x.d.action ≠ .process) (hncsa : crossingSynAck p x = false)
    (hAg : AgreedOk v rShift p a) :
    AgreedOk v rShift (p ++ [.received x]) a := by
  have hns : x.seg.isSyn = false ∨ x.d.action ≠ .process := Or.inr hnp
  have hps := peerSyn_snoc_tw (p := p) hns
  have hpss := peerSyns_snoc_tw (p := p) hns hncsa
  have hos := ourSyns_snoc_received_tw p x
  have hcs := crossingSyns_snoc_tw (p := p) hns
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  have hcas : crossingAckSeen (p ++ [.received x]) = crossingAckSeen p := by
    unfold crossingAckSeen
    rw [txs_snoc_received_tw, hrxs]
    cases (txs p).find? (·.seg.isInitialSyn) with
    | none => rfl
    | some _ =>
      dsimp only
      have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hnp
      rw [List.any_append, List.any_cons, List.any_nil]; simp [hbf]
  have hco : crossingOptionsSettled (p ++ [.received x]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hpss, hos]
  unfold AgreedOk at hAg ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hco]
  exact hAg

theorem agreedOk_snoc_tw_nonSyn {v : IpVersion} {rShift : Nat} {p : List Event} {x : Rx} {a : Agreed}
    (hns : x.seg.isSyn = false)
    (hAg : AgreedOk v rShift p a)
    (hset : crossingSyns p = true → crossingOptionsSettled p = false → crossingAckSeen (p ++ [.received x]) = true →
      (windowScaleSeen p = false → a.rcvShift = 0 ∧ a.sndShift = 0) ∧
      ((!((peerSyns p).any (fun o => !o.tsValues.isEmpty) && (ourSyns p).any (fun o => !o.tsValues.isEmpty))) = true →
        a.tsOk = false)) :
    AgreedOk v rShift (p ++ [.received x]) a := by
  have hncsa : crossingSynAck p x = false := by
    have hns0 : x.seg.header.flags.syn = false := hns
    unfold crossingSynAck Segment.isSynAck
    cases (txs p).find? (·.seg.isInitialSyn) <;>
      cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;> simp [hns0]
  have hps := peerSyn_snoc_tw (p := p) (Or.inl hns)
  have hpss := peerSyns_snoc_tw (p := p) (Or.inl hns) hncsa
  have hos := ourSyns_snoc_received_tw p x
  have hcs := crossingSyns_snoc_tw (p := p) (Or.inl hns)
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  unfold AgreedOk at hAg ⊢
  rw [hps, hhs, hpss, hos, hcs, hws]
  refine ⟨hAg.1, fun hseen => ?_⟩
  obtain ⟨hws_ag, hts_ag⟩ := hAg.2 hseen
  by_cases hcr : crossingSyns p = true
  · simp only [hcr, ↓reduceIte] at hws_ag hts_ag ⊢
    by_cases hco0 : crossingOptionsSettled p = true
    · have hco' : crossingOptionsSettled (p ++ [.received x]) = true := by
        unfold crossingOptionsSettled at hco0 ⊢
        rw [hos, hpss]
        simp only [Bool.or_eq_true] at hco0 ⊢
        rcases hco0 with hcas0 | hboth
        · left
          unfold crossingAckSeen at hcas0 ⊢
          rw [txs_snoc_received_tw,
            show rxs (p ++ [.received x]) = rxs p ++ [x] by simp [rxs, List.filterMap_append, Event.rx?]]
          cases hf : (txs p).find? (·.seg.isInitialSyn) with
          | none => rw [hf] at hcas0; cases hcas0
          | some ours => rw [hf] at hcas0; dsimp only at hcas0 ⊢; rw [List.any_append, hcas0]; rfl
        · exact Or.inr hboth
      simp only [hco0, hco', ↓reduceIte] at hws_ag hts_ag ⊢
      exact ⟨hws_ag, hts_ag⟩
    · have hco0f : crossingOptionsSettled p = false := by cases h0 : crossingOptionsSettled p <;> simp_all
      by_cases hco' : crossingOptionsSettled (p ++ [.received x]) = true
      · have hcas' : crossingAckSeen (p ++ [.received x]) = true := by
          unfold crossingOptionsSettled at hco0f hco'
          rw [hos, hpss] at hco'
          simp only [Bool.or_eq_false_iff] at hco0f
          simp only [hco0f.2, Bool.or_false] at hco'
          exact hco'
        obtain ⟨hw0, ht0⟩ := hset hcr hco0f hcas'
        simp only [hco', ↓reduceIte]
        constructor
        · by_cases hw : windowScaleSeen p = true
          · simp only [hw, ↓reduceIte] at hws_ag ⊢; exact hws_ag
          · have hwf : windowScaleSeen p = false := by cases h0 : windowScaleSeen p <;> simp_all
            simp only [hwf, Bool.false_eq_true, ↓reduceIte]; exact hw0 hwf
        · by_cases ht : ((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
              (ourSyns p).any (fun o => !o.tsValues.isEmpty)) = true
          · simp only [ht, ↓reduceIte] at hts_ag ⊢; exact hts_ag
          · have htf : ((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
                (ourSyns p).any (fun o => !o.tsValues.isEmpty)) = false := by
              cases h0 : ((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
                (ourSyns p).any (fun o => !o.tsValues.isEmpty)) <;> simp_all
            simp only [htf, Bool.false_eq_true, ↓reduceIte]; exact ht0 (by simp [htf])
      · have hco'f : crossingOptionsSettled (p ++ [.received x]) = false := by
          cases h0 : crossingOptionsSettled (p ++ [.received x]) <;> simp_all
        simp only [hco0f, hco'f, Bool.false_eq_true, ↓reduceIte] at hws_ag hts_ag ⊢
        exact ⟨hws_ag, hts_ag⟩
  · have hcrf : crossingSyns p = false := by cases h0 : crossingSyns p <;> simp_all
    simp only [hcrf, Bool.false_eq_true, ↓reduceIte] at hws_ag hts_ag ⊢
    exact ⟨hws_ag, hts_ag⟩

theorem validTraceUntimed_snoc_tw {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (x : Rx)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hports : ∀ y ∈ p.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ ev ∈ p, ev.time ≤ x.t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpab : pendingAbort a p = false)
    (hnla : lastAck a p = false)
    (htw_lt : x.t < twAnchor a p + 2 * mslMs)
    (hCap' : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → (sndState a (p ++ [.received x])).maxWnd ≤ cap)
    (hAg' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (p ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap0, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, fun cap hc => ⟨hCap' cap hc, (hCap0 cap hc).2⟩, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    intro u hu v hv
    simp only [List.filterMap_cons, List.filterMap_nil, List.mem_append, List.mem_singleton] at hu hv
    rcases hu with hu | rfl <;> rcases hv with hv | rfl
    · exact hPorts u hu v hv
    · exact hports u hu
    · exact (hports v hv).symm
    · rfl
  · exact timesOk_snoc_tw p (.received x) hTimes ht
  · intro hany
    rw [txs_snoc_received_tw] at hany
    have h1 := hTsClk hany
    have hfn : bytesSent (p ++ [.received x]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_received_tw p x t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_received_tw] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [TcpLayerTopDataRfc.take_snoc_of_le hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.received x]).take n = p ++ [Event.received x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_received_tw]
        have hrxs : (rxs (p ++ [.received x])).length = (rxs p).length + 1 := by
          simp [rxs, List.filterMap_append, Event.rx?]
        rw [hrxs]
        have h0 := hAckCnt.1 p.length
        rw [List.take_length] at h0; omega
    · intro pe hpe
      rw [withPrefix_snoc_tw, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc_tw, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨hAg', hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h _ => absurd h (by simp [hnla]),
        fun _ hge => absurd hge (Nat.not_le.mpr htw_lt),
        hrecv⟩

/-! ### Shared private helpers for `EndpointTraceUntimed` on `tr ++ [.received x m]` -/

private theorem forall_prefixes_snoc_tw {M : Type} {P : List (Entry M) × Entry M → Prop}
    {tr : List (Entry M)} {e : Entry M}
    (h1 : ∀ pe ∈ prefixes tr, P pe) (h2 : P (tr, e)) :
    ∀ pe ∈ prefixes (tr ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc_tw, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact h1 pe h
  · exact h2

private theorem lt_of_getElem?_snoc_ne_tw {α : Type} {l : List α} {x y : α} {k : Nat}
    (h : (l ++ [x])[k]? = some y) (hne : y ≠ x) : k < l.length :=
  (TcpLayerTopDataRfc.lt_length_of_getElem?_snoc_ne h hne.symm).1

private theorem getElem?_snoc_lt_tw {α : Type} {l : List α} {x : α} {k : Nat}
    (hk : k < l.length) : (l ++ [x])[k]? = l[k]? :=
  List.getElem?_append_left hk

private theorem take_snoc_le_tw {α : Type} (l : List α) (x : α) {k : Nat}
    (hk : k ≤ l.length) : (l ++ [x]).take k = l.take k :=
  List.take_append_of_le_length hk

private theorem inResponse_snoc_le_tw {M : Type} (tr : List (Entry M)) (e : Entry M)
    {i k : Nat} (hk : k ≤ tr.length) :
    inResponse (tr ++ [e]) i k = inResponse tr i k :=
  TcpLayerTopDataRfc.inResponse_snoc_of_le tr e i k hk

private theorem reactionEnd_snoc_nonReaction_tw {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [e]) j = reactionEnd tr j :=
  TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr e j hj hnr

private theorem maxSmssInRange_snoc_lt_tw {M : Type} (tr : List (Entry M)) (e : Entry M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e]) lo hi = maxSmssInRange tr lo hi :=
  TcpLayerTopDataRfc.maxSmssInRange_snoc_of_lt tr e lo hi hhi

private theorem range_filter_snoc_tw {n : Nat} {p : Nat → Bool} (hpn : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]; simp [hpn]

private theorem rtoAtReaction_snoc_nonReaction_tw {M : Type} (rto : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (hnr : e.isReaction = false) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction rto a (tr ++ [e]) j = rtoAtReaction rto a tr j := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_nonReaction_tw tr e hnr hj]
  have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hj
  rw [take_snoc_le_tw tr e hre_le]

private theorem lt_of_inResponse_tw {M : Type} {tr : List (Entry M)} {j i : Nat}
    (hir : inResponse tr j i = true) : j < i := by
  unfold inResponse at hir
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hir
  exact hir.1

private theorem no_closed_of_not_ended_tw {M : Type} {tr : List (Entry M)}
    (hne : ended (proj tr) = false) :
    ∀ (k : Nat) t c, tr[k]? ≠ some (Entry.wire (.closed t c)) := by
  intro k t c hk
  have hmem_tr : (Entry.wire (.closed t c) : Entry M) ∈ tr := List.mem_of_getElem? hk
  have hmem_p : Event.closed t c ∈ proj tr :=
    List.mem_filterMap.mpr ⟨.wire (.closed t c), hmem_tr, rfl⟩
  have haux : ∀ acc xs (ev : Event), ev ∈ xs → ∃ pre, (pre, ev) ∈ withPrefixAux acc xs := by
    intro acc xs ev; induction xs generalizing acc with
    | nil => intro h; cases h
    | cons u v ih =>
      intro h; simp only [List.mem_cons] at h
      rcases h with rfl | hr
      · exact ⟨acc, List.mem_cons_self ..⟩
      · obtain ⟨pre, hpre⟩ := ih (acc ++ [u]) hr
        exact ⟨pre, List.mem_cons_of_mem _ hpre⟩
  obtain ⟨pre, hpre⟩ := haux [] (proj tr) (.closed t c) hmem_p
  unfold ended at hne
  have h1 := List.any_eq_false.mp hne (pre, .closed t c) hpre
  simp at h1

private theorem entry_not_sent_of_received {M : Type} (x : Rx) (m : RecvMore) (s : Tx) (ms : SendMore) :
    (Entry.received x m : Entry M) ≠ .sent s ms := fun h => by cases h
private theorem entry_not_user_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (c : UserCall) :
    (Entry.received x m : Entry M) ≠ .user t c := fun h => by cases h
private theorem entry_not_rep_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (r : Report) :
    (Entry.received x m : Entry M) ≠ .report t r := fun h => by cases h
private theorem entry_not_rtt_of_received {M : Type} (x : Rx) (m : RecvMore) (t r : Nat) :
    (Entry.received x m : Entry M) ≠ .rtt t r := fun h => by cases h
private theorem entry_not_tim_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) :
    (Entry.received x m : Entry M) ≠ .timerExpired t := fun h => by cases h
private theorem entry_not_icmp_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (ic : IcmpError M) :
    (Entry.received x m : Entry M) ≠ .icmp t ic := fun h => by cases h
private theorem entry_not_loss_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (y : UInt32) :
    (Entry.received x m : Entry M) ≠ .lossDetected t y := fun h => by cases h
private theorem entry_not_cong_of_received {M : Type} (x : Rx) (m : RecvMore) (t : Nat) (c : CongestionVars) :
    (Entry.received x m : Entry M) ≠ .congestion t c := fun h => by cases h
private theorem entry_not_wire_of_received {M : Type} (x : Rx) (m : RecvMore) (ev : Event) :
    (Entry.received x m : Entry M) ≠ .wire ev := fun h => by cases h

/-- Core `EndpointTraceUntimed` preservation for appending `.received x m` onto a
live `TIME-WAIT` endpoint trace (`timeWait = true`, `una = nxt`, `finDone = true`).
Works for both stay (`dropSilent`/`replyAck`/`process`) and `reset`! -/
theorem endpoint_snoc_tw_core {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (x : Rx) (m : RecvMore)
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hports : ∀ y ∈ (proj tr).filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ ev ∈ tr, ev.time ≤ x.t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (htw : timeWait a (proj tr) = true)
    (hph_sync : phase a (proj tr) = .synchronized)
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (htw_lt : x.t < twAnchor a (proj tr) + 2 * mslMs)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hCap' : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → (sndState a (proj tr ++ [.received x])).maxWnd ≤ cap)
    (hAg' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (proj tr ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a (proj tr) x)
    (hnabort : tr.any Entry.abortCall = false)
    (hm_loc : m.localAddress = net.localAddress)
    (hm_rr : x.arrival.returnRoute = none)
    (offer : x.d.timestampOffer = tsOfferSetting a tr reopened)
    (challenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened := by
  have htw0 := htw
  unfold timeWait at htw0
  simp only [Bool.and_eq_true] at htw0
  obtain ⟨⟨hac, hofa⟩, hpf_some⟩ := htw0
  have hnla : lastAck a (proj tr) = false := by unfold lastAck; simp [hac]
  have hpf_not_none : (peerFinSeq a (proj tr)).isNone = false := by
    cases h : peerFinSeq a (proj tr) with
    | none => rw [h] at hpf_some; cases hpf_some
    | some _ => rfl
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h => by unfold Segment.isSyn at h; unfold Segment.isInitialSyn; simp [h]) id
  have hproj : proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
    simp [proj, List.filterMap_append, Entry.event?]
  have htr_p : ∀ ev ∈ proj tr, ev.time ≤ x.t := by
    intro ev hev
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    have hle := ht en hen
    cases en with
    | sent s _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | received r _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | wire w => simp [Entry.event?] at hpr; subst hpr; exact hle
    | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; exact hle
    | _ => simp [Entry.event?] at hpr
  rcases het with
    ⟨hShape, hTimes, hCfgV, hTsEq, hValid,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimCl, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoLoss1,
    hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtCl⟩
  set e : Entry M := .received x m
  set tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have hne_rtt : ∀ t r, e ≠ Entry.rtt t r := fun _ _ h => by dsimp only [e] at h; cases h
  have hno_closed_in_tr := no_closed_of_not_ended_tw hne
  have hnot_last_recv_eq : ∀ i xr mr, tr'[i]? = some (.received xr mr) → i = tr.length → xr = x ∧ mr = m := by
    intro i xr mr hi hieq; subst hieq
    simp only [tr', e, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq, Entry.received.injEq] at hi
    exact ⟨hi.1.symm, hi.2.symm⟩
  have hnot_out_end : ∀ (s : Tx) (n : SendMore) (xr : Rx) (mr : RecvMore) (i : Nat),
      tr'[tr.length]? = some (.received xr mr) →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState a (proj (tr'.take tr.length))) y = true ∧
        lt32 y (sndState a (proj (tr'.take (tr.length + 1)))).una = true) → False := by
    intro s n xr mr i _ ⟨y, _, hout, _⟩
    rw [take_snoc_le_tw tr e (le_refl _), List.take_length] at hout
    unfold outstanding inRange32 at hout
    rw [huna_nxt, UInt32.sub_self, UInt32.toNat_zero] at hout
    cases h : SerialArithmetic.distance SerialArithmetic.tcpBits (sndState a (proj tr)).nxt.toNat y.toNat <;>
      simp [h] at hout
  refine ⟨?_, ?_, hCfgV, hTsEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ShapeOk
    intro ev hev; rw [List.mem_append, List.mem_singleton] at hev
    rcases hev with h | rfl
    · exact hShape ev h
    · trivial
  · -- EntryTimesOk
    intro i j hij u v hu hv
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hv).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq
      have hv' : v = e := Option.some.inj (by simpa [tr'] using hv.symm)
      subst hv'
      rw [getElem?_snoc_lt_tw (by omega)] at hu
      exact ht u (List.mem_of_getElem? hu)
    · rw [getElem?_snoc_lt_tw (by omega)] at hu hv
      exact hTimes i j hij u v hu hv
  · -- ValidTraceUntimed
    rw [hproj]
    exact validTraceUntimed_snoc_tw cfgOf secret net tolPpm a (proj tr) x hValid hports htr_p
      hne hnrst hnpab hnla htw_lt hCap' hAg' hrecv
  · -- RttClearOk
    exact forall_prefixes_snoc_tw hRttClear trivial
  · -- RetransmitTimingOk
    exact forall_prefixes_snoc_tw hRetxTim trivial
  · -- TimeoutResendOk
    intro i j t0 hij hi hne0
    dsimp only
    intro s ms hj hsack hmid hlt hdata hretx z hz
    have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
    rw [take_snoc_le_tw tr e (by omega)] at hne0 hsack
    rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)] at hlt
    rw [take_snoc_le_tw tr e (by omega)] at hretx hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
      hmid k hik hkj r m' (by rwa [getElem?_snoc_lt_tw (by omega)])
    obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
      hTimResend i j t0 hij hi hne0 s ms hj hsack hmid' hlt hdata hretx z hz
    exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
      by rwa [take_snoc_le_tw tr e (by omega)], hocc⟩
  · -- RttSamplesOk
    intro k tk r hk
    have hklt := lt_of_getElem?_snoc_ne_tw hk (hne_rtt tk r).symm
    rw [getElem?_snoc_lt_tw hklt] at hk
    obtain ⟨j, xr, mr, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp k tk r hk
    refine ⟨j, xr, mr, hjk, by rwa [take_snoc_le_tw tr e (by omega)],
      by rwa [take_snoc_le_tw tr e (by omega)], by rwa [take_snoc_le_tw tr e (by omega)], ?_⟩
    rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ |
      ⟨hts_on, ts_i, ts_s, ts_n, hts_lt, hts_at, hts_r, hts_ts⟩
    · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt_tw (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)], by rwa [take_snoc_le_tw tr e (by omega)], hr,
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    · exact Or.inr ⟨by rwa [take_snoc_le_tw tr e (by omega)], ts_i, ts_s, ts_n, hts_lt,
        by rwa [getElem?_snoc_lt_tw (by omega)], hts_r, hts_ts⟩
  · -- RttPerRttOk
    intro i j s n xr mr hij _ hi hj hss hso hocc hsamp
    have hj_le : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hocc)
    · have hjlt : j < tr.length := by omega
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hss
      rw [take_snoc_le_tw tr e (by omega)] at hso
      rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)] at hocc
      have hsamp' := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsamp
      obtain ⟨k, hik, hkre, tk, rk, hk⟩ := hNoRtt i j s n xr mr hij hi hj hss hso hocc hsamp'
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hjlt], tk, rk,
        by rwa [getElem?_snoc_lt_tw hklt]⟩
  · -- R1Ok
    intro i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
    have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m z n).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
    rw [take_snoc_le_tw tr e (by omega)] at hss1
    rw [take_snoc_le_tw tr e (by omega)] at hss2 hreach hpa
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
      fun k hik hkj w o hk hsw =>
        hmid k hik hkj w o (by rwa [getElem?_snoc_lt_tw (by omega)])
          (by rwa [take_snoc_le_tw tr e (by omega)])
    obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
    refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt_tw (by omega)]⟩, fun hron => ?_⟩
    rw [take_snoc_le_tw tr e (by omega)] at hron
    obtain ⟨k2, t2, h2a, h2b, hk2⟩ := hrep hron
    have hk2lt : k2 < tr.length := by have := h2a.1; omega
    refine ⟨k2, t2, ?_, ?_, by rwa [getElem?_snoc_lt_tw hk2lt]⟩
    · obtain ⟨ha, hb, hc⟩ := h2a
      refine ⟨ha, fun l hl1 hl2 => ?_, fun l rl ml hl1 hl2 hget => ?_⟩
      · rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)]
        exact hb l hl1 hl2
      · rw [getElem?_snoc_lt_tw (by omega)] at hget
        rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)]
        exact hc l rl ml hl1 hl2 hget
    · rwa [take_snoc_le_tw tr e (by omega)]
  · -- R2Ok
    refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m z n).symm
      rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj hss y hocc hout r2 hr2
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_tim_of_received x m ti).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at heo hr2 hreach hpa
      have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
      rcases hk with hk | ⟨hph, hpo, hk⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          Or.inl (by rwa [getElem?_snoc_lt_tw hklt])⟩
      · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          Or.inr ⟨by rwa [take_snoc_le_tw tr e (by omega)],
            by rwa [take_snoc_le_tw tr e (by omega)],
            by rwa [getElem?_snoc_lt_tw hklt]⟩⟩
  · -- TimeoutCloseOk
    intro i ti c' hc' hi
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti c')).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    exact False.elim (hno_closed_in_tr i ti c' hi)
  · -- KeepAliveOk
    exact forall_prefixes_snoc_tw hKeepAlive trivial
  · -- CongestionRecordsOk
    exact hCongRec.snoc_nonSend_nonRecord (entry_not_sent_of_received x m) (entry_not_cong_of_received x m)
  · -- CaPerRttOk
    intro i j s n xr mr hij hi hj hss hout
    have hj_le : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hout)
    · have hjlt : j < tr.length := by omega
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hss
      rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)] at hout
      have hre_eq := reactionEnd_snoc_nonReaction_tw tr e hnr hjlt
      have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := TcpLayerTopDataRfc.reactionEnd_gt tr j
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_lt_tw tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc_tw (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n xr mr hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr e (by omega)]
  · -- CwndBoundOk
    exact forall_prefixes_snoc_tw hCwndBnd trivial
  · -- EceTimerOk
    refine ⟨fun i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
      fun i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hmay hred hcv
      rw [take_snoc_le_tw tr e (by omega)] at hnew
      obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
        hEceTim.1 i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
        by rwa [rtoAtReaction_snoc_nonReaction_tw cfg.rto a tr e hnr hilt]⟩
    · have hklt := lt_of_getElem?_snoc_ne_tw hk (entry_not_tim_of_received x m tk).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hklt] at hk
      rw [take_snoc_le_tw tr e (by omega)] at hmay hred hcv
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) :=
        fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt_tw (by omega)])
      rw [rtoAtReaction_snoc_nonReaction_tw cfg.rto a tr e hnr hilt]
      exact hEceTim.2 i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
  · -- EcnResponseOk
    intro i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
    have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s n).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
    rw [take_snoc_le_tw tr e (by omega)] at hest hmay hcv hred
    rw [take_snoc_le_tw tr e (by omega)] at hss
    obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
      hEcnResp i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
    exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
      by rwa [take_snoc_le_tw tr e (by omega)], by rwa [take_snoc_le_tw tr e (by omega)]⟩
  · -- CwndReducedOk
    refine ⟨fun i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp => ?_,
      fun i ti hi hest hect j s ms hij hj hnsyn hnd hnp => ?_,
      fun i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
      fun i ti hi => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hcv hrec hect
      rw [take_snoc_le_tw tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hest hect
      rw [take_snoc_le_tw tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j s ms hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hest hmay hect hcv hred
      rw [take_snoc_le_tw tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ :=
        hCwndRed.2.2.1 i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.cwndReduced ti)).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
      refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt_tw (by omega)]; exact hmid k hjk hki tk, ?_⟩
      rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨xr, mr, hj, h1, h2, h3, h4⟩
      · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt_tw (by omega)],
          by rwa [take_snoc_le_tw tr e (by omega)], hlt, by rwa [take_snoc_le_tw tr e (by omega)]⟩
      · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt_tw (by omega)]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt_tw (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨xr, mr, by rwa [getElem?_snoc_lt_tw (by omega)], h1, h2,
          by rwa [take_snoc_le_tw tr e (by omega)], by rwa [take_snoc_le_tw tr e (by omega)]⟩))
  · -- CloseReportOk (notice `hi_lt : i + 1 < tr'.length` gives `i < tr.length`!)
    intro i hi_lt
    refine ⟨fun xr mr hi hact => ?_, fun ti cl hi hfin => ?_⟩
    · have hilt : i < tr.length := by simp [tr'] at hi_lt; omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      have hi1 : i + 1 < tr.length := hNoReset i xr mr hi hact
      obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 xr mr hi hact
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr e (by omega)]; exact hk⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti cl)).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      exact False.elim (hno_closed_in_tr i ti cl hi)
  · -- UrgentReportOk (vacuous at `i = tr.length` because `(peerFinSeq a (proj tr)).isNone = false`!)
    intro i xr mr hi _ hact
    dsimp only
    intro hest hfin uOff huo hcu hup
    have hi_le : i < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
    by_cases hieq : i = tr.length
    · subst hieq
      rw [take_snoc_le_tw tr e (le_refl _), List.take_length, hpf_not_none] at hfin
      cases hfin
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i xr mr hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hn⟩
  · -- SendUrgentOk
    exact forall_prefixes_snoc_tw hSendUrg trivial
  · -- WindowUpdateBackedOk
    intro i s ms hi
    dsimp only
    intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_sent_of_received x m s ms).symm
    have hjlt : j < tr.length := by omega
    rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
    rw [take_snoc_le_tw tr e (by omega)] at hba hwu hall ⊢
    rw [take_snoc_le_tw tr e (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
      fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt_tw (by omega)])
    exact hWinUpd i s ms hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
  · -- UserCallsStateOk
    exact forall_prefixes_snoc_tw hUserState trivial
  · -- OpenOk
    refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j s ms hij hj hsyn => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_user_of_received x m ti ci).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
      refine ⟨(fun l hl => ?_), (fun b r hci hb hval j s ms hij hj hsyn hmid => ?_), h3⟩
      · obtain ⟨hla, hs, hr⟩ := h1 l hl
        refine ⟨hla, fun s ms hmem => ?_, fun xr mr hmem => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hs s ms h
          · exact absurd h.symm (entry_not_sent_of_received x m s ms)
        · rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hr xr mr h
          · obtain ⟨rfl, rfl⟩ := Entry.received.inj h
            rw [← hla]; exact hm_loc
      · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
        rw [getElem?_snoc_lt_tw hjlt] at hj
        have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
            y.seg.header.flags.syn = false :=
          fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt_tw (by omega)])
        obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j s ms hij hj hsyn hmid'
        exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
          fun n hjn => haddr n (by rwa [getElem?_snoc_lt_tw hjlt] at hjn)⟩
    · have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j s ms hij hj hsyn
      exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
  · -- PushOk
    intro hnf; exact forall_prefixes_snoc_tw (hPush hnf) trivial
  · -- IcmpOk
    obtain ⟨hIcmp, hPmtu⟩ := hIcmp
    refine ⟨?_, hPmtu.append_neutral [e]
      (fun i ts ic => by cases i <;> simp [e, entry_not_icmp_of_received x m])
      (fun i ts limit => by cases i <;> simp [e, entry_not_wire_of_received x m])⟩
    refine ⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_rep_of_received x m ti _).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      exact hIcmp.1 i ti ci hi
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_icmp_of_received x m ti ie).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
      · rw [take_snoc_le_tw tr e (by omega)] at hinf hron
        have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
        obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
        exact ⟨t', by rwa [getElem?_snoc_lt_tw hi1]⟩
      · refine ⟨fun s ms hk hrst => ?_, fun tk hk => ?_⟩
        · have hklt := lt_of_getElem?_snoc_ne_tw hk (entry_not_sent_of_received x m s ms).symm
          have hi1 : i + 1 < tr.length := by omega
          rw [getElem?_snoc_lt_tw hklt] at hk
          rw [take_snoc_le_tw tr e (by omega)]
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
            fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk
              exact ⟨t', r, by rwa [getElem?_snoc_lt_tw (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 s ms hk hrst
        · have hklt := lt_of_getElem?_snoc_ne_tw hk (entry_not_wire_of_received x m (.closed tk .abort)).symm
          rw [getElem?_snoc_lt_tw hklt] at hk
          exact False.elim (hno_closed_in_tr k tk .abort hk)
  · -- IpFieldsOk
    exact forall_prefixes_snoc_tw hIpFields trivial
  · -- LossRecoveryOk
    refine ⟨fun i ti y hi _ hep => ?_, _root_.TcpProtoSpec.recoveryRoundOk_snoc_nonSend hLossRec.2.1 (entry_not_sent_of_received x m),
      fun i xr mr hi hrep _ => ?_, fun i xr mr hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
      fun i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
      fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_loss_of_received x m ti y).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hle⟩
    · have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hieq, take_snoc_le_tw tr e (le_refl _), List.take_length,
          repairs_tw_false hiss huna_nxt hnsyn_i] at hrep
        cases hrep
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_tw hilt] at hi
        rw [take_snoc_le_tw tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i xr mr hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
          by rwa [getElem?_snoc_lt_tw hklt], hle⟩
    · have hklt := lt_of_getElem?_snoc_ne_tw hk (entry_not_cong_of_received x m tk cv).symm
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hieq, take_snoc_le_tw tr e (le_refl _), List.take_length,
          repairs_tw_false hiss huna_nxt hnsyn_i] at hrep
        cases hrep
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hklt] at hk
        rw [take_snoc_le_tw tr e (by omega)] at hrep
        rw [take_snoc_le_tw tr e (by omega)] at hcub hpc
        rw [reactionEnd_snoc_nonReaction_tw tr e hnr hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hbj e' hj
          have hm := hmid j hij hbj e' (by rwa [getElem?_snoc_lt_tw (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [reactionEnd_snoc_nonReaction_tw tr e hnr hilt]; exact hre) pc'
              (by rwa [take_snoc_le_tw tr e (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i xr mr hi hrep k tk cv hrek hk hcub hmid' pc hpc
    · have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq; exact False.elim (hnot_out_end s n x' m' i' hj hout)
      · have hjlt : j < tr.length := by omega
        have hi'lt : i' < tr.length := by omega
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hi'lt] at hi'
        rw [getElem?_snoc_lt_tw hjlt] at hj
        rw [take_snoc_le_tw tr e (by omega)] at hrep
        rw [take_snoc_le_tw tr e (by omega)] at hss
        rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)] at hout
        have hre_eq := reactionEnd_snoc_nonReaction_tw tr e hnr hjlt
        have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := TcpLayerTopDataRfc.reactionEnd_gt tr j
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_lt_tw tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_tw (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hbk e' hk
          have hm := hmid k hik hbk e' (by rwa [getElem?_snoc_lt_tw (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [reactionEnd_snoc_nonReaction_tw tr e hnr hilt]; exact hre) pc'
              (by rwa [take_snoc_le_tw tr e (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr e (by omega)]
    · dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_loss_of_received x m ti y).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hpc, h1, h2, h3, h4⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_sent_of_received x m s n).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hss hep hr
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc_tw (by simp [e])]
      refine le_trans (le_of_eq (congrArg List.length ?_))
        (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr)
      apply List.filter_congr; intro k hk
      have hklt : k < tr.length := List.mem_range.mp hk
      rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr e (by omega)]
  · -- LocalAddressOk
    intro i j s ms hij hj
    have hjlt := lt_of_getElem?_snoc_ne_tw hj (entry_not_sent_of_received x m s ms).symm
    have hilt : i < tr.length := by omega
    rw [getElem?_snoc_lt_tw hjlt] at hj
    obtain ⟨h1, h2⟩ := hLocAddr i j s ms hij hj
    exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt_tw hilt] at hi),
      fun y n hi => h2 y n (by rwa [getElem?_snoc_lt_tw hilt] at hi)⟩
  · -- ReturnRouteFromOptionOk
    intro xr mr hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h
    · exact hRetRoute xr mr h
    · obtain ⟨rfl, rfl⟩ := Entry.received.inj h
      intro hsome; rw [hm_rr] at hsome; cases hsome
  · -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    exact forall_prefixes_snoc_tw hSendData trivial
  · exact forall_prefixes_snoc_tw hSendAfter trivial
  · exact forall_prefixes_snoc_tw hFinAfter trivial
  · exact forall_prefixes_snoc_tw hAbortCall (fun h => by rw [hnabort] at h; cases h)
  · exact forall_prefixes_snoc_tw hRecvData trivial
  · -- AbortCloseOk
    intro i ti hi
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti .abort)).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    exact False.elim (hno_closed_in_tr i ti .abort hi)
  · -- RefusedOk
    exact forall_prefixes_snoc_tw hRefused trivial
  · -- CloseCallOk
    refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti .userClose)).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      exact False.elim (hno_closed_in_tr i ti .userClose hi)
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_user_of_received x m ti .close).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hlv hph ⊢
      obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
  · -- LossDetectedOk, SynRequiresOpenOk
    exact forall_prefixes_snoc_tw hLossDet trivial
  · exact forall_prefixes_snoc_tw hSynReq (fun hph0 _ => by rw [hph_sync] at hph0; cases hph0)
  · -- UserTimeoutOk
    refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_tim_of_received x m ti).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hexp
      have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rwa [getElem?_snoc_lt_tw hklt],
          fun j hij hjk s ms => by rw [getElem?_snoc_lt_tw (by omega)]; exact hns j hij hjk s ms⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr e (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
    · have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti .timeout)).symm
      rw [getElem?_snoc_lt_tw hilt] at hi
      exact False.elim (hno_closed_in_tr i ti .timeout hi)
  · -- ReportSoundOk
    refine ⟨?_, ?_, ?_, ?_⟩
    rotate_left
    · exact timestampOfferOk_snoc (fun s n eq => (entry_not_sent_of_received x m s n eq).elim)
        (fun _ _ eq _ => by dsimp only [e] at eq; cases eq; exact offer) hTsOffer
    · exact hChallenge.snoc (fun _ _ eq => by dsimp only [e] at eq; cases eq; exact challenge)
    · exact hIsn.snoc_nonSend (entry_not_sent_of_received x m)
    intro i ti r hi
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_rep_of_received x m ti r).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    have hrs := hRepSound i ti r hi
    cases r with
    | closedNormally =>
      obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
      have hji := lt_of_inResponse_tw hir
      exact ⟨j, tc, cl, by rwa [inResponse_snoc_le_tw tr e (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], hfin⟩
    | aborted =>
      rcases hrs with ⟨j, xr, mr, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
        ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
      · have hji := lt_of_inResponse_tw hir
        exact Or.inl ⟨j, xr, mr, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)], hact⟩
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)]⟩)
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)]⟩))
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)]⟩)))
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)]⟩)))
    | refused =>
      obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
      have hji := lt_of_inResponse_tw hir
      exact ⟨j, x, m, by rwa [inResponse_snoc_le_tw tr e (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], hact,
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | closing =>
      obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
      have hji := lt_of_inResponse_tw hir
      exact ⟨j, tu, by rwa [inResponse_snoc_le_tw tr e (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | icmp ipv6 typ code =>
      obtain ⟨j, ti', ie, hir, hj, h1, h2, h3, h4, hinf⟩ := hrs
      have hji := lt_of_inResponse_tw hir
      exact ⟨j, ti', ie, by rwa [inResponse_snoc_le_tw tr e (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], h1, h2, h3, h4,
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | excessiveRetransmission =>
      obtain ⟨y, ho, hreach, hpa⟩ := hrs
      exact ⟨y, by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | userTimeout =>
      rcases hrs with ⟨j, tc, hir, hj, hexp⟩ | ⟨j, te, hir, hj, hexp⟩
      · have hji := lt_of_inResponse_tw hir
        exact Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)],
          by rwa [take_snoc_le_tw tr e (by omega)]⟩
      · have hji := lt_of_inResponse_tw hir
        exact Or.inr ⟨j, te, by rwa [inResponse_snoc_le_tw tr e (by omega)],
          by rwa [getElem?_snoc_lt_tw (by omega)],
          by rwa [take_snoc_le_tw tr e (by omega)]⟩
    | urgent n =>
      obtain ⟨j, xr, mr, hji, hre, hj, hact, hest, hfin, uOff, huo, hlt, hup, hn⟩ := hrs
      exact ⟨j, xr, mr, hji, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr (by omega)],
        by rwa [getElem?_snoc_lt_tw (by omega)], hact,
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)], uOff,
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)],
        by rwa [take_snoc_le_tw tr e (by omega)]⟩

/-- Non-reset `TIME-WAIT` arrival (`x.d.action ∈ { .dropSilent, .replyAck, .process }`):
preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`. -/
theorem endpoint_snoc_tw_stay {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (x : Rx) (m : RecvMore)
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hports : ∀ y ∈ (proj tr).filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ ev ∈ tr, ev.time ≤ x.t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (htw : timeWait a (proj tr) = true)
    (hph_sync : phase a (proj tr) = .synchronized)
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (htw_lt : x.t < twAnchor a (proj tr) + 2 * mslMs)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hCap' : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → (sndState a (proj tr ++ [.received x])).maxWnd ≤ cap)
    (hAg' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (proj tr ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a (proj tr) x)
    (hnabort : tr.any Entry.abortCall = false)
    (hm_loc : m.localAddress = net.localAddress)
    (hm_rr : x.arrival.returnRoute = none)
    (offer : x.d.timestampOffer = tsOfferSetting a tr reopened)
    (challenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened := by
  have het' := endpoint_snoc_tw_core cfgOf secret net tolPpm cfg a tr reopened x m het hno
    hports ht hne hnrst hnpab htw hph_sync hiss huna_nxt htw_lt hnsyn hCap' hAg' hrecv hnabort hm_loc hm_rr offer challenge
  have htw0 := htw
  unfold timeWait at htw0
  simp only [Bool.and_eq_true] at htw0
  have hpf_some := htw0.2
  have hpf_not_none : (peerFinSeq a (proj tr)).isNone = false := by
    cases h : peerFinSeq a (proj tr) with
    | none => rw [h] at hpf_some; cases hpf_some
    | some _ => rfl
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h => by unfold Segment.isSyn at h; unfold Segment.isInitialSyn; simp [h]) id
  have hne_reset : x.d.action ≠ .reset := by
    rcases hact_stay with h | h | h <;> rw [h] <;> intro h0 <;> cases h0
  rcases hno with ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoLoss1,
    hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtCl⟩
  set e : Entry M := .received x m
  set tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have hno_closed_in_tr := no_closed_of_not_ended_tw hne
  have hnot_last_recv_eq : ∀ i xr mr, tr'[i]? = some (.received xr mr) → i = tr.length → xr = x ∧ mr = m := by
    intro i xr mr hi hieq; subst hieq
    simp only [tr', e, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq, Entry.received.injEq] at hi
    exact ⟨hi.1.symm, hi.2.symm⟩
  have hnot_out_end : ∀ (s : Tx) (n : SendMore) (xr : Rx) (mr : RecvMore) (i : Nat),
      tr'[tr.length]? = some (.received xr mr) →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState a (proj (tr'.take tr.length))) y = true ∧
        lt32 y (sndState a (proj (tr'.take (tr.length + 1)))).una = true) → False := by
    intro s n xr mr i _ ⟨y, _, hout, _⟩
    rw [take_snoc_le_tw tr e (le_refl _), List.take_length] at hout
    unfold outstanding inRange32 at hout
    rw [huna_nxt, UInt32.sub_self, UInt32.toNat_zero] at hout
    cases h : SerialArithmetic.distance SerialArithmetic.tcpBits (sndState a (proj tr)).nxt.toNat y.toNat <;>
      simp [h] at hout
  refine ⟨het', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i xr mr hi hact
    have hi_le : i < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
    by_cases hieq : i = tr.length
    · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq; exact absurd hact hne_reset
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      have := hNoReset i xr mr hi hact; simp [tr']; omega
  · intro i ti cl hi hcl
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti cl)).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    have := hNoClosed i ti cl hi hcl; simp [tr']; omega
  · intro i xr mr hi hact
    dsimp only
    intro hest hfin uOff huo hcu hup
    have hi_le : i < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
    by_cases hieq : i = tr.length
    · subst hieq; rw [take_snoc_le_tw tr e (le_refl _), List.take_length, hpf_not_none] at hfin; cases hfin
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i xr mr hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hn⟩
  · intro i ti ic hi hsoft hinf hron
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_icmp_of_received x m ti ic).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hinf hron
    have := hNoIcmp i ti ic hi hsoft hinf hron; simp [tr']; omega
  · intro i ti hi hlv hph
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_user_of_received x m ti .close).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hlv hph ⊢
    obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
    exact ⟨by simp [tr']; omega, fun hq => by have := h2 hq; simp [tr']; omega⟩
  · intro i ti hi y heo r2 hr2 hreach hpa
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_tim_of_received x m ti).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at heo hr2 hreach hpa
    have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp [tr']; omega
  · intro i ti y hi hep
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_loss_of_received x m ti y).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hep ⊢
    obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
      by rwa [getElem?_snoc_lt_tw hklt], hle⟩
  · intro i xr mr hi hrep
    have hi_le : i < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
    by_cases hieq : i = tr.length
    · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
      rw [hieq, take_snoc_le_tw tr e (le_refl _), List.take_length,
        repairs_tw_false hiss huna_nxt hnsyn_i] at hrep
      cases hrep
    · have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i xr mr hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
        by rwa [getElem?_snoc_lt_tw hklt], hle⟩
  · intro i ti y hi
    dsimp only; intro hdisj
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_loss_of_received x m ti y).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hdisj ⊢
    obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
    have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hilt],
      by rwa [getElem?_snoc_lt_tw hklt], hpc, h1, h2, h3, h4⟩
  · intro i j s n xr mr hij hi hj hss hso hocc hsamp
    have hj_le : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hocc)
    · have hjlt : j < tr.length := by omega
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr e (by omega)] at hss
      rw [take_snoc_le_tw tr e (by omega)] at hso
      rw [take_snoc_le_tw tr e (by omega), take_snoc_le_tw tr e (by omega)] at hocc
      have hsamp' := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsamp
      obtain ⟨k, hik, hkre, tk, rk, hk⟩ := hNoRtt i j s n xr mr hij hi hj hss hso hocc hsamp'
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction_tw tr e hnr hjlt], tk, rk,
        by rwa [getElem?_snoc_lt_tw hklt]⟩
  · intro i ti hi hexp
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_tim_of_received x m ti).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    rw [take_snoc_le_tw tr e (by omega)] at hexp
    have := hNoUtExp i ti hi hexp; simp [tr']; omega
  · intro i ti hi hexp
    have hilt := lt_of_getElem?_snoc_ne_tw hi (entry_not_wire_of_received x m (.closed ti .timeout)).symm
    rw [getElem?_snoc_lt_tw hilt] at hi
    exact False.elim (hno_closed_in_tr i ti .timeout hi)

/-- Exact-seq `<RST>` `TIME-WAIT` arrival (`x.d.action = .reset`), followed immediately by
`.report x.t .aborted`: closes the incarnation with `EndpointTraceUntimed`,
`NoPendingEndpointObligations`, `owedReplies = []`, `pendingAbort = false`, `ended = true`,
`RetransmittedOnExpiry`, and `ActiveOpenSentOk`! -/
theorem endpoint_snoc_tw_reset {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (x : Rx) (m : RecvMore)
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hports : ∀ y ∈ (proj tr).filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ ev ∈ tr, ev.time ≤ x.t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (htw : timeWait a (proj tr) = true)
    (hph_sync : phase a (proj tr) = .synchronized)
    (hiss : (sndState a (proj tr)).iss.isSome = true)
    (huna_nxt : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (htw_lt : x.t < twAnchor a (proj tr) + 2 * mslMs)
    (hact_rst : x.d.action = .reset)
    (hAg' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (proj tr ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a (proj tr) x)
    (hnabort : tr.any Entry.abortCall = false)
    (hm_loc : m.localAddress = net.localAddress)
    (hm_rr : x.arrival.returnRoute = none)
    (offer : x.d.timestampOffer = tsOfferSetting a tr reopened)
    (challenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x) :
    let tr2 := tr ++ [.received x m, .report x.t .aborted]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened ∧
    NoPendingEndpointObligations cfg a tr2 reopened ∧
    owedReplies a (proj tr2) = [] ∧
    pendingAbort a (proj tr2) = false ∧
    ended (proj tr2) = true ∧
    RetransmittedOnExpiry a tr2 ∧
    ActiveOpenSentOk net a tr2 := by
  intro tr2
  have hnp : x.d.action ≠ .process := by rw [hact_rst]; intro h; cases h
  have htw0 := htw
  unfold timeWait at htw0
  simp only [Bool.and_eq_true] at htw0
  obtain ⟨⟨hac, hofa⟩, hpf_some⟩ := htw0
  have hpf_not_none : (peerFinSeq a (proj tr)).isNone = false := by
    cases h : peerFinSeq a (proj tr) with
    | none => rw [h] at hpf_some; cases hpf_some
    | some _ => rfl
  have hCap' : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → (sndState a (proj tr ++ [.received x])).maxWnd ≤ cap := by
    intro cap hcap
    have hst := sndState_snoc_tw hiss huna_nxt (Or.inr hnp)
    have hbf : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hnp
    rw [hst.2.2.2.2]; simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (het.2.2.2.2.1.2.2.2.1 cap hcap).1
  -- Step 1: `tr1 := tr ++ [.received x m]` satisfies `EndpointTraceUntimed`
  set tr1 : List (Entry M) := tr ++ [.received x m]
  have het1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr1 reopened :=
    endpoint_snoc_tw_core cfgOf secret net tolPpm cfg a tr reopened x m het hno
      hports ht hne hnrst hnpab htw hph_sync hiss huna_nxt htw_lt (Or.inr hnp) hCap' hAg' hrecv hnabort hm_loc hm_rr offer challenge
  have htr2_eq : tr2 = tr1 ++ [.report x.t .aborted] := by simp [tr2, tr1]
  have hproj1 : proj tr1 = proj tr ++ [.received x] := by
    simp [tr1, proj, List.filterMap_append, Entry.event?]
  have hproj2 : proj tr2 = proj tr1 := by
    rw [htr2_eq]; simp [proj, List.filterMap_append, Entry.event?]
  have hre_barrier : ∀ j, j < tr.length → reactionEnd tr2 j = reactionEnd tr1 j := by
    intro j hj
    unfold reactionEnd
    have hdrop : tr2.drop (j + 1) = tr1.drop (j + 1) ++ [.report x.t .aborted] := by
      rw [htr2_eq, List.drop_append_of_le_length (by simp [tr1]; omega)]
    rw [hdrop]
    have hsplit : tr1.drop (j + 1) = tr.drop (j + 1) ++ [Entry.received x m] := by
      simp only [tr1]; rw [List.drop_append_of_le_length (by omega)]
    rw [hsplit]
    have htw_app : ∀ (xs ys : List (Entry M)),
        ((xs ++ [Entry.received x m]) ++ ys).takeWhile Entry.isReaction =
        (xs ++ [Entry.received x m]).takeWhile Entry.isReaction := by
      intro xs ys; induction xs with
      | nil => simp [List.takeWhile, Entry.isReaction]
      | cons u v ih =>
        simp only [List.cons_append, List.takeWhile]
        cases u.isReaction
        · rfl
        · exact congrArg (u :: ·) ih
    dsimp only; rw [htw_app]
  have hre_lt1 : ∀ j, j < tr.length → reactionEnd tr1 j < tr1.length := fun j hj => by
    have h1 : reactionEnd tr1 j = reactionEnd tr j := reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hj
    have h2 := TcpLayerTopDataRfc.reactionEnd_le_length tr j hj
    rw [h1]; simp only [tr1, List.length_append, List.length_singleton]; omega
  have hre_last : reactionEnd tr2 tr.length = tr.length + 2 := by
    unfold reactionEnd
    have hdrop : tr2.drop (tr.length + 1) = [.report x.t .aborted] := by
      rw [htr2_eq, List.drop_append_of_le_length (by simp [tr1])]
      simp [tr1]
    rw [hdrop]; simp [List.takeWhile, Entry.isReaction]
  -- Helper lemmas for `tr2 = tr1 ++ [.report x.t .aborted]`
  set er : Entry M := .report x.t .aborted
  have hne_r_rtt : ∀ t r, er ≠ Entry.rtt t r := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_sent : ∀ s ms, er ≠ Entry.sent s ms := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_recv : ∀ xr mr, er ≠ Entry.received xr mr := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_user : ∀ t c, er ≠ Entry.user t c := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_tim : ∀ t, er ≠ Entry.timerExpired t := fun _ h => by dsimp only [er] at h; cases h
  have hne_r_icmp : ∀ t ic, er ≠ Entry.icmp t ic := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_loss : ∀ t y, er ≠ Entry.lossDetected t y := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_cong : ∀ t c, er ≠ Entry.congestion t c := fun _ _ h => by dsimp only [er] at h; cases h
  have hne_r_wire : ∀ ev, er ≠ Entry.wire ev := fun _ h => by dsimp only [er] at h; cases h
  have hht1 : ∀ ev ∈ tr1, ev.time ≤ x.t := by
    intro ev hev; simp only [tr1, List.mem_append, List.mem_singleton] at hev
    rcases hev with h | rfl; exact ht ev h; exact le_refl _
  have hno_closed_tr1 : ∀ (k : Nat) t c, tr1[k]? ≠ some (Entry.wire (.closed t c)) := by
    intro k t c hk
    have hklt := lt_of_getElem?_snoc_ne_tw hk (entry_not_wire_of_received x m (.closed t c)).symm
    rw [getElem?_snoc_lt_tw hklt] at hk
    exact no_closed_of_not_ended_tw hne k t c hk
  have htr1_len : tr1.length = tr.length + 1 := by simp [tr1]
  have hno1_reset : ∀ i xr mr, tr1[i]? = some (.received xr mr) → xr.d.action = .reset → i < tr1.length := by
    intro i xr mr hi _; exact (List.getElem?_eq_some_iff.mp hi).1
  -- Extract `het1` components and `hno` components
  rcases het1 with
    ⟨hShape1, hTimes1, hCfgV1, hTsEq1, hVu1,
     hRttClear1, hRetxTim1, hTimResend1, hRttSamp1, hRttP1,
     hR1_1, hR2_1, hTimCl1, hKeepAlive1, hCongRec1,
     hCaPerRtt1, hCwndBnd1, hEceTim1, hEcnResp1, hCwndRed1,
     hCloseRep1, hUrgRep1, hSendUrg1, hWinUpd1, hUserState1,
     hOpen1, hPush1, hIcmp1, hIpFields1, hLossRec1,
     hLocAddr1, hRetRoute1, hSendData1, hSendAfter1, hFinAfter1,
     hAbortCall1, hRecvData1, hAbortClose1, hRefused1, hCloseCall1,
     hLossDet1, hSynReq1, hUserTim1, hRepSound1, hTsOffer1, hChallenge1, hIsn1⟩
  rcases hno with ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2, hNoLoss1,
    hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtCl⟩
  -- For any `j < tr1.length` that is NOT `tr.length`, `j < tr.length` so `reactionEnd tr2 j = reactionEnd tr1 j`!
  have hre_tr1 : ∀ j, j < tr.length → reactionEnd (tr1 ++ [er]) j = reactionEnd tr1 j := fun j hj => by
    rw [← htr2_eq]; exact hre_barrier j hj
  have hlt_tr_of_not_recv : ∀ j (en : Entry M), tr1[j]? = some en →
      (∀ xr mr, en ≠ .received xr mr) → j < tr.length := by
    intro j en hj hne_rx
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rw [htr1_len] at this; exact this
    by_cases hjeq : j = tr.length
    · subst hjeq
      simp only [tr1, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hj
      exact absurd hj.symm (hne_rx x m)
    · omega
  have hlt_tr_of_recv_proc : ∀ j xr mr, tr1[j]? = some (.received xr mr) → xr.d.action = .process → j < tr.length := by
    intro j xr mr hj hact
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rw [htr1_len] at this; exact this
    by_cases hjeq : j = tr.length
    · subst hjeq
      simp only [tr1, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq, Entry.received.injEq] at hj
      rw [← hj.1, hact_rst] at hact; cases hact
    · omega
  have hlt_tr_of_repairs : ∀ j xr mr, tr1[j]? = some (.received xr mr) →
      repairs a (tr1.take j) xr = true → j < tr.length := by
    intro j xr mr hj hrep
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rw [htr1_len] at this; exact this
    by_cases hjeq : j = tr.length
    · subst hjeq
      simp only [tr1, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq, Entry.received.injEq] at hj
      rw [← hj.1, take_snoc_le_tw tr (.received x m) (le_refl _), List.take_length,
        repairs_tw_false hiss huna_nxt (Or.inr hnp)] at hrep
      cases hrep
    · omega
  have hlt_tr_of_out : ∀ (s : Tx) (xr : Rx) (mr : RecvMore) (j : Nat),
      tr1[j]? = some (.received xr mr) →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState a (proj (tr1.take j))) y = true ∧
        lt32 y (sndState a (proj (tr1.take (j + 1)))).una = true) → j < tr.length := by
    intro s xr mr j hj ⟨y, _, hout, _⟩
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; rw [htr1_len] at this; exact this
    by_cases hjeq : j = tr.length
    · subst hjeq
      rw [take_snoc_le_tw tr (.received x m) (le_refl _), List.take_length] at hout
      unfold outstanding inRange32 at hout
      rw [huna_nxt, UInt32.sub_self, UInt32.toNat_zero] at hout
      cases h : SerialArithmetic.distance SerialArithmetic.tcpBits (sndState a (proj tr)).nxt.toNat y.toNat <;>
        simp [h] at hout
    · omega
  -- Prove `EndpointTraceUntimed` on `tr2 = tr1 ++ [er]`
  have het2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr2 reopened := by
    rw [htr2_eq]
    refine ⟨?_, ?_, hCfgV1, hTsEq1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev; rw [List.mem_append, List.mem_singleton] at hev
      rcases hev with h | rfl; exact hShape1 ev h; trivial
    · -- EntryTimesOk
      intro i j hij u v hu hv
      have hjlt : j < tr1.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hv).1; simpa using this
      by_cases hjeq : j = tr1.length
      · subst hjeq
        have hv' : v = er := Option.some.inj (by simpa using hv.symm)
        subst hv'
        rw [getElem?_snoc_lt_tw (by omega)] at hu
        exact hht1 u (List.mem_of_getElem? hu)
      · rw [getElem?_snoc_lt_tw (by omega)] at hu hv
        exact hTimes1 i j hij u v hu hv
    · rw [← htr2_eq, hproj2]; exact hVu1
    · exact forall_prefixes_snoc_tw hRttClear1 trivial
    · exact forall_prefixes_snoc_tw hRetxTim1 trivial
    · -- TimeoutResendOk
      intro i j t0 hij hi hne0
      dsimp only
      intro s ms hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
      have hilt : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hne0 hsack
      rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)] at hlt
      rw [take_snoc_le_tw tr1 er (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr1[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_snoc_lt_tw (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend1 i j t0 hij hi hne0 s ms hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
        by rwa [take_snoc_le_tw tr1 er (by omega)], hocc⟩
    · -- RttSamplesOk
      intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne_tw hk (hne_r_rtt tk r).symm
      rw [getElem?_snoc_lt_tw hklt] at hk
      obtain ⟨j, xr, mr, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp1 k tk r hk
      refine ⟨j, xr, mr, hjk, by rwa [take_snoc_le_tw tr1 er (by omega)],
        by rwa [take_snoc_le_tw tr1 er (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)], ?_⟩
      rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ |
        ⟨hts_on, ts_i, ts_s, ts_n, hts_lt, hts_at, hts_r, hts_ts⟩
      · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt_tw (by omega)],
          by rwa [take_snoc_le_tw tr1 er (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)], hr,
          by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
      · exact Or.inr ⟨by rwa [take_snoc_le_tw tr1 er (by omega)], ts_i, ts_s, ts_n, hts_lt,
          by rwa [getElem?_snoc_lt_tw (by omega)], hts_r, hts_ts⟩
    · -- RttPerRttOk
      intro i j s n xr mr hij _ hi hj hss hso hocc hsamp
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_recv xr mr).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hss
      rw [take_snoc_le_tw tr1 er (by omega)] at hso
      rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)] at hocc
      have hjlt := hlt_tr_of_out s xr mr j hj hocc
      have hsamp1 := (rttSamplingPossible_append a tr1 [er] i j hjlt1).mp hsamp
      have hsamp0 := (rttSamplingPossible_append a tr [.received x m] i j hjlt).mp hsamp1
      obtain ⟨k, hik, hkre, tk, rk, hk⟩ := hNoRtt i j s n xr mr hij
        (by rw [← getElem?_snoc_lt_tw (x := Entry.received x m) (by omega)]; exact hi)
        (by rw [← getElem?_snoc_lt_tw (x := Entry.received x m) hjlt]; exact hj)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := i) (by omega)]; exact hss)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := j) (by omega)]; exact hso)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := j) (by omega),
              ← take_snoc_le_tw tr (Entry.received x m) (k := j + 1) (by omega)]; exact hocc) hsamp0
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre0 : reactionEnd tr1 j = reactionEnd tr j :=
        reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hjlt
      refine ⟨k, hik, by rw [hre_tr1 j hjlt, hre0]; exact hkre, tk, rk, ?_⟩
      rw [getElem?_snoc_lt_tw (by omega)]
      show (tr ++ [Entry.received x m])[k]? = _
      rw [getElem?_snoc_lt_tw hklt]; exact hk
    · -- R1Ok
      intro i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      have hjlt := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent z n).symm
      have hilt : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt] at hi; rw [getElem?_snoc_lt_tw hjlt] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hss1
      rw [take_snoc_le_tw tr1 er (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr1[k]? = some (.sent w o) →
          streamSend a (proj (tr1.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_snoc_lt_tw (by omega)])
            (by rwa [take_snoc_le_tw tr1 er (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1_1 i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt_tw (by omega)]⟩, fun hron => ?_⟩
      rw [take_snoc_le_tw tr1 er (by omega)] at hron
      obtain ⟨k2, t2, h2a, h2b, hk2⟩ := hrep hron
      have hk2lt : k2 < tr1.length := by have := h2a.1; omega
      refine ⟨k2, t2, ?_, ?_, by rwa [getElem?_snoc_lt_tw hk2lt]⟩
      · obtain ⟨ha, hb, hc⟩ := h2a
        refine ⟨ha, fun l hl1 hl2 => ?_, fun l rl ml hl1 hl2 hget => ?_⟩
        · rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)]
          exact hb l hl1 hl2
        · rw [getElem?_snoc_lt_tw (by omega)] at hget
          rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)]
          exact hc l rl ml hl1 hl2 hget
      · rwa [take_snoc_le_tw tr1 er (by omega)]
    · -- R2Ok
      refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent z n).symm
        rw [getElem?_snoc_lt_tw hjlt] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hss hout hr2 ⊢
        exact hR2_1.1 j z n hj hss y hocc hout r2 hr2
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_tim ti).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.timerExpired ti) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr1.length := by rw [htr1_len]; omega
        obtain ⟨k, tk, hir, hk⟩ := hR2_1.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            Or.inl (by rwa [getElem?_snoc_lt_tw hklt])⟩
        · have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            Or.inr ⟨by rwa [take_snoc_le_tw tr1 er (by omega)],
              by rwa [take_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw hklt]⟩⟩
    · intro i ti c' hc' hi
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti c')).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti c' hi)
    · exact forall_prefixes_snoc_tw hKeepAlive1 trivial
    · -- CongestionRecordsOk
      exact hCongRec1.snoc_nonSend_nonRecord hne_r_sent hne_r_cong
    · -- CaPerRttOk
      intro i j s n xr mr hij hi hj hss hout
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_recv xr mr).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hss
      rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)] at hout
      have hjlt := hlt_tr_of_out s xr mr j hj hout
      have hre_eq := hre_tr1 j hjlt
      have hre_le : reactionEnd tr1 j ≤ tr.length := by
        rw [reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hjlt]
        exact TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
      have hhi_lt : reactionEnd tr1 j - 1 < tr1.length := by
        have : j + 1 ≤ reactionEnd tr1 j := TcpLayerTopDataRfc.reactionEnd_gt tr1 j
        rw [htr1_len]; omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_lt_tw tr1 er hhi_lt]
      simp only [List.length_append, List.length_singleton]
      rw [range_filter_snoc_tw (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt1 i j s n xr mr hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr1.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr1 er (by omega)]
    · exact forall_prefixes_snoc_tw hCwndBnd1 trivial
    · -- EceTimerOk
      refine ⟨fun i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s n).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        have hilt := hlt_tr_of_recv_proc i xr mr hi hact
        rw [take_snoc_le_tw tr1 er (by omega)] at hmay hred hcv
        rw [take_snoc_le_tw tr1 er (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim1.1 i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        have hrto_eq : rtoAtReaction cfg.rto a (tr1 ++ [er]) i = rtoAtReaction cfg.rto a tr1 i := by
          unfold rtoAtReaction; rw [hre_tr1 i hilt]
          have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr1 i hilt1
          rw [take_snoc_le_tw tr1 er hre_le]
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)], by rwa [hrto_eq]⟩
      · have hklt1 := lt_of_getElem?_snoc_ne_tw hk (hne_r_tim tk).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hklt1] at hk
        have hilt := hlt_tr_of_recv_proc i xr mr hi hact
        rw [take_snoc_le_tw tr1 er (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr1[j]? = some e' →
            (match e' with | .timerExpired _ => False | _ => True) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt_tw (by omega)])
        have hrto_eq : rtoAtReaction cfg.rto a (tr1 ++ [er]) i = rtoAtReaction cfg.rto a tr1 i := by
          unfold rtoAtReaction; rw [hre_tr1 i hilt]
          have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr1 i hilt1
          rw [take_snoc_le_tw tr1 er hre_le]
        rw [hrto_eq]
        exact hEceTim1.2 i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    · -- EcnResponseOk
      intro i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s n).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hest hmay hcv hred
      rw [take_snoc_le_tw tr1 er (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp1 i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
        by rwa [take_snoc_le_tw tr1 er (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
    · -- CwndReducedOk
      refine ⟨fun i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j s ms hij hj hnsyn hnd hnp => ?_,
        fun i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hcv hrec hect
        rw [take_snoc_le_tw tr1 er (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed1.1 i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hest hect
        rw [take_snoc_le_tw tr1 er (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed1.2.1 i ti hi hest hect j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s n).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hest hmay hect hcv hred
        rw [take_snoc_le_tw tr1 er (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed1.2.2.1 i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.cwndReduced ti)).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed1.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt_tw (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨xr, mr, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt_tw (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)], hlt, by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt_tw (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt_tw (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨xr, mr, by rwa [getElem?_snoc_lt_tw (by omega)], h1, h2,
            by rwa [take_snoc_le_tw tr1 er (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)]⟩))
    · -- CloseReportOk: handles `i = tr.length` via `k = tr.length + 1` (`er = .report x.t .aborted`, `resetReport` in TIME-WAIT)!
      intro i hi_lt
      refine ⟨fun xr mr hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        by_cases hieq : i = tr.length
        · subst hieq
          refine ⟨tr.length + 1, x.t, ?_, ?_⟩
          · unfold inResponse; simp; intro k hk; exact Or.inl hk
          · rw [List.getElem?_append_right (by rw [htr1_len])]
            simp [htr1_len, er, tr1, List.take_left, resetReport, hph_sync]
        · have hi1 : i + 1 < tr1.length := by rw [htr1_len]; omega
          obtain ⟨k, tk, hir, hk⟩ := (hCloseRep1 i hi1).1 xr mr hi hact
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr1 er (by omega)]; exact hk⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti cl)).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        exact False.elim (hno_closed_tr1 i ti cl hi)
    · -- UrgentReportOk
      intro i xr mr hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_recv_proc i xr mr hi hact
      rw [take_snoc_le_tw tr1 er (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ :=
        hUrgRep1 i xr mr hi (hre_lt1 i hilt) hact hest hfin uOff huo hcu hup
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hn⟩
    · exact forall_prefixes_snoc_tw hSendUrg1 trivial
    · -- WindowUpdateBackedOk
      intro i s ms hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_sent s ms).symm
      have hjlt1 : j < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hba hwu hall ⊢
      rw [take_snoc_le_tw tr1 er (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr1[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt_tw (by omega)])
      exact hWinUpd1 i s ms hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    · exact forall_prefixes_snoc_tw hUserState1 trivial
    · -- OpenOk
      refine ⟨fun i ti ci hi => ?_, fun i ti ci er0 hi l b r hci hbad j s ms hij hj hsyn => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_user ti ci).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen1.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j s ms hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun s ms hmem => ?_, fun xr mr hmem => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h | h; exact hs s ms h; exact absurd h.symm (hne_r_sent s ms)
          · rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h | h; exact hr xr mr h; exact absurd h.symm (hne_r_recv xr mr)
        · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
          rw [getElem?_snoc_lt_tw hjlt1] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr1[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt_tw (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j s ms hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt_tw (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt_tw hjlt1] at hjn)⟩
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen1.2 i ti ci er0 hi l b r hci hbad j s ms hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt_tw (by omega)]⟩
    · intro hnf; exact forall_prefixes_snoc_tw (hPush1 hnf) trivial
    · -- IcmpOk
      obtain ⟨hIcmp1, hPmtu1⟩ := hIcmp1
      refine ⟨?_, hPmtu1.append_neutral [er]
        (fun i ts ic => by cases i <;> simp [er])
        (fun i ts limit => by cases i <;> simp [er])⟩
      refine ⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩
      · have hi_le : i < tr1.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
        by_cases hieq : i = tr1.length
        · subst hieq; simp [er] at hi
        · have hilt1 : i < tr1.length := by omega
          rw [getElem?_snoc_lt_tw hilt1] at hi; exact hIcmp1.1 i ti ci hi
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_icmp ti ie).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.icmp ti ie) hi (fun _ _ h => by cases h)
        have hi1 : i + 1 < tr1.length := by rw [htr1_len]; omega
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le_tw tr1 er (by omega)] at hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp1.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt_tw hi1]⟩
        · refine ⟨fun s ms hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt1 := lt_of_getElem?_snoc_ne_tw hk (hne_r_sent s ms).symm
            rw [getElem?_snoc_lt_tw hklt1] at hk
            rw [take_snoc_le_tw tr1 er (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr1[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt_tw (by omega)] at hj⟩
            exact ((hIcmp1.2 i ti ie hi hi1).2 hsoft k hik hrep').1 s ms hk hrst
          · have hklt1 := lt_of_getElem?_snoc_ne_tw hk (hne_r_wire (.closed tk .abort)).symm
            rw [getElem?_snoc_lt_tw hklt1] at hk
            exact False.elim (hno_closed_tr1 k tk .abort hk)
    · exact forall_prefixes_snoc_tw hIpFields1 trivial
    · -- LossRecoveryOk
      refine ⟨fun i ti y hi _ hep => ?_, recoveryRoundOk_snoc_nonSend hLossRec1.2.1 hne_r_sent,
        fun i xr mr hi hrep _ => ?_, fun i xr mr hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_loss ti y).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.lossDetected ti y) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hLossRec1.1 i ti y hi (hre_lt1 i hilt) hep
        have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hle⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        rw [take_snoc_le_tw tr1 er (by omega)] at hrep
        have hilt := hlt_tr_of_repairs i xr mr hi hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hLossRec1.2.2.1 i xr mr hi hrep (hre_lt1 i hilt)
        have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hle⟩
      · have hklt1 := lt_of_getElem?_snoc_ne_tw hk (hne_r_cong tk cv).symm
        have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hklt1] at hk
        rw [take_snoc_le_tw tr1 er (by omega)] at hrep
        have hilt := hlt_tr_of_repairs i xr mr hi hrep
        rw [take_snoc_le_tw tr1 er (by omega)] at hcub hpc
        rw [hre_tr1 i hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr1[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr1 i ≤ j →
                 ∀ pc', congestionNow (tr1.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hbj e' hj
          have hm := hmid j hij hbj e' (by rwa [getElem?_snoc_lt_tw (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [hre_tr1 i hilt]; exact hre) pc'
              (by rwa [take_snoc_le_tw tr1 er (by omega)])
          | _ => exact hm
        exact hLossRec1.2.2.2.1 i xr mr hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_recv x' m').symm
        have hi'lt1 : i' < tr1.length := by omega
        have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hi'lt1] at hi'
        rw [getElem?_snoc_lt_tw hjlt1] at hj
        rw [take_snoc_le_tw tr1 er (by omega)] at hrep
        rw [take_snoc_le_tw tr1 er (by omega)] at hss
        rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)] at hout
        have hjlt := hlt_tr_of_out s x' m' j hj hout
        have hre_eq := hre_tr1 j hjlt
        have hre_le : reactionEnd tr1 j ≤ tr.length := by
          rw [reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hjlt]
          exact TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
        have hhi_lt : reactionEnd tr1 j - 1 < tr1.length := by
          have : j + 1 ≤ reactionEnd tr1 j := TcpLayerTopDataRfc.reactionEnd_gt tr1 j
          rw [htr1_len]; omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_lt_tw tr1 er hhi_lt]
        simp only [List.length_append, List.length_singleton]
        rw [range_filter_snoc_tw (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr1 j - 1 → ∀ e', tr1[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr1 i ≤ k →
                 ∀ pc', congestionNow (tr1.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hbk e' hk
          have hm := hmid k hik hbk e' (by rwa [getElem?_snoc_lt_tw (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hre pc' hpc'
            exact hm (by rw [hre_tr1 i (by omega)]; exact hre) pc'
              (by rwa [take_snoc_le_tw tr1 er (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec1.2.2.2.2.1 i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr1.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr1 er (by omega)]
      · dsimp only; intro hdisj
        have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_loss ti y).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.lossDetected ti y) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ :=
          hLossRec1.2.2.2.2.2.1 i ti y hi (hre_lt1 i hilt) hdisj
        have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt],
          hpc, h1, h2, h3, h4⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_sent s n).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        rw [take_snoc_le_tw tr1 er (by omega)] at hss hep hr
        simp only [List.length_append, List.length_singleton]
        rw [range_filter_snoc_tw (by simp [er])]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec1.2.2.2.2.2.2 i s n ep r hi hss hep hr)
        apply List.filter_congr; intro k hk
        have hklt : k < tr1.length := List.mem_range.mp hk
        rw [getElem?_snoc_lt_tw hklt, take_snoc_le_tw tr1 er (by omega)]
    · -- LocalAddressOk
      intro i j s ms hij hj
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_sent s ms).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hjlt1] at hj
      obtain ⟨h1, h2⟩ := hLocAddr1 i j s ms hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt_tw hilt1] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt_tw hilt1] at hi)⟩
    · intro xr mr hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h; exact hRetRoute1 xr mr h; exact absurd h.symm (hne_r_recv xr mr)
    · exact forall_prefixes_snoc_tw hSendData1 trivial
    · exact forall_prefixes_snoc_tw hSendAfter1 trivial
    · exact forall_prefixes_snoc_tw hFinAfter1 trivial
    · exact forall_prefixes_snoc_tw hAbortCall1 (fun _ => trivial)
    · exact forall_prefixes_snoc_tw hRecvData1 trivial
    · intro i ti hi
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti .abort)).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti .abort hi)
    · exact forall_prefixes_snoc_tw hRefused1 trivial
    · -- CloseCallOk
      refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti .userClose)).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti .userClose hi)
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_user ti .close).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.user ti .close) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at hlv hph ⊢
        have hi_tr : tr[i]? = some (.user ti .close) := by rwa [getElem?_snoc_lt_tw hilt] at hi
        have hlv_tr : connectionLive a (tr.take i) reopened = true := by
          rwa [take_snoc_le_tw tr (.received x m) (by omega)] at hlv
        have hph_tr : phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent := by
          rwa [take_snoc_le_tw tr (.received x m) (by omega)] at hph
        obtain ⟨hnc1, hnc2⟩ := hNoClose i ti hi_tr hlv_tr hph_tr
        have hi1 : i + 1 < tr1.length := by rw [htr1_len]; omega
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall1.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
        · have hq_tr : 0 < queued a (tr.take i) := by
            rwa [take_snoc_le_tw tr (.received x m) (by omega)] at hq
          have hi2 : i + 2 < tr1.length := by have := hnc2 hq_tr; rw [htr1_len]; omega
          obtain ⟨k, tk, hir, hk⟩ := (hCloseCall1.2 i ti hi hlv hph).2 hq hi2
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
    · exact forall_prefixes_snoc_tw hLossDet1 trivial
    · exact forall_prefixes_snoc_tw hSynReq1 trivial
    · -- UserTimeoutOk
      refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_tim ti).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hilt := hlt_tr_of_not_recv i (.timerExpired ti) hi (fun _ _ h => by cases h)
        rw [take_snoc_le_tw tr1 er (by omega)] at hexp
        have hi2 : i + 2 < tr1.length := by
          rw [getElem?_snoc_lt_tw hilt] at hi
          rw [take_snoc_le_tw tr (.received x m) (by omega)] at hexp
          have := hNoUtExp i ti hi hexp; rw [htr1_len]; omega
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim1.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)], by rwa [getElem?_snoc_lt_tw hklt],
            fun j hij hjk s ms => by rw [getElem?_snoc_lt_tw (by omega)]; exact hns j hij hjk s ms⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim1.1 i ti hi hexp).2 hi2
          have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_tw tr1 er (by omega)], by rwa [getElem?_snoc_lt_tw hklt]⟩
      · have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti .timeout)).symm
        rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti .timeout hi)
    · -- ReportSoundOk: `i = tr1.length` (`er = .report x.t .aborted`) points to `j = tr.length` (`received x m`)!
      refine ⟨?_, ?_, ?_, ?_⟩
      rotate_left
      · exact timestampOfferOk_snoc (fun s n eq => (hne_r_sent s n eq).elim)
          (fun _ _ eq _ => by simp [er] at eq) hTsOffer1
      · exact hChallenge1.snoc_nonReceive (fun _ _ eq => by simp [er] at eq)
      · exact hIsn1.snoc_nonSend hne_r_sent
      intro i ti r hi
      have hi_le : i < tr1.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      by_cases hieq : i = tr1.length
      · subst hieq
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          er, Option.some.injEq, Entry.report.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        left
        refine ⟨tr.length, x, m, ?_, ?_, hact_rst⟩
        · unfold inResponse; simp [htr1_len]; intro k hk; exact Or.inl hk
        · rw [getElem?_snoc_lt_tw (by rw [htr1_len]; omega)]
          simp [tr1]
      · have hilt1 : i < tr1.length := by omega
        rw [getElem?_snoc_lt_tw hilt1] at hi
        have hrs := hRepSound1 i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse_tw hir
          exact ⟨j, tc, cl, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rwa [getElem?_snoc_lt_tw (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, xr, mr, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inl ⟨j, xr, mr, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)], hact⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)]⟩)
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)]⟩))
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)]⟩)))
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse_tw hir
          exact ⟨j, x, m, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rwa [getElem?_snoc_lt_tw (by omega)], hact,
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse_tw hir
          exact ⟨j, tu, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rwa [getElem?_snoc_lt_tw (by omega)], by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, ti', ie, hir, hj, h1, h2, h3, h4, hinf⟩ := hrs
          have hji := lt_of_inResponse_tw hir
          exact ⟨j, ti', ie, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
            by rwa [getElem?_snoc_lt_tw (by omega)], h1, h2, h3, h4,
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | excessiveRetransmission =>
          obtain ⟨y, ho, hreach, hpa⟩ := hrs
          exact ⟨y, by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | userTimeout =>
          rcases hrs with ⟨j, tc, hir, hj, hexp⟩ | ⟨j, te, hir, hj, hexp⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)],
              by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
          · have hji := lt_of_inResponse_tw hir
            exact Or.inr ⟨j, te, by rwa [inResponse_snoc_le_tw tr1 er (by omega)],
              by rwa [getElem?_snoc_lt_tw (by omega)],
              by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
        | urgent n =>
          obtain ⟨j, xr, mr, hji, hre, hj, hact, hest, hfin, uOff, huo, hlt, hup, hn⟩ := hrs
          have hjlt := hlt_tr_of_recv_proc j xr mr hj hact
          exact ⟨j, xr, mr, hji, by rwa [hre_tr1 j hjlt],
            by rwa [getElem?_snoc_lt_tw (by omega)], hact,
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)], uOff,
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)],
            by rwa [take_snoc_le_tw tr1 er (by omega)]⟩
  -- Prove `NoPendingEndpointObligations` on `tr2`
  have hno2 : NoPendingEndpointObligations cfg a tr2 reopened := by
    rw [htr2_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i xr mr hi _
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
      simp; omega
    · intro i ti cl hi _
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti cl)).symm
      simp; omega
    · intro i xr mr hi hact
      dsimp only; intro hest hfin uOff huo hcu hup
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_recv_proc i xr mr hi hact
      rw [take_snoc_le_tw tr1 er (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ :=
        hUrgRep1 i xr mr hi (hre_lt1 i hilt) hact hest hfin uOff huo hcu hup
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hn⟩
    · intro i ti ic hi _ _ _; have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_icmp ti ic).symm; simp; omega
    · intro i ti hi _ _
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_user ti .close).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_not_recv i (.user ti .close) hi (fun _ _ h => by cases h)
      exact ⟨by simp; omega, fun _ => by simp [htr1_len]; omega⟩
    · intro i ti hi _ _ _ _ _ _; have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_tim ti).symm; simp; omega
    · intro i ti y hi hep
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_loss ti y).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_not_recv i (.lossDetected ti y) hi (fun _ _ h => by cases h)
      rw [take_snoc_le_tw tr1 er (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hLossRec1.1 i ti y hi (hre_lt1 i hilt) hep
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hle⟩
    · intro i xr mr hi hrep
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_recv xr mr).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      rw [take_snoc_le_tw tr1 er (by omega)] at hrep
      have hilt := hlt_tr_of_repairs i xr mr hi hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hLossRec1.2.2.1 i xr mr hi hrep (hre_lt1 i hilt)
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt], hle⟩
    · intro i ti y hi
      dsimp only; intro hdisj
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_loss ti y).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_not_recv i (.lossDetected ti y) hi (fun _ _ h => by cases h)
      rw [take_snoc_le_tw tr1 er (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ :=
        hLossRec1.2.2.2.2.2.1 i ti y hi (hre_lt1 i hilt) hdisj
      have hklt : k < tr1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [hre_tr1 i hilt], by rwa [getElem?_snoc_lt_tw hklt],
        hpc, h1, h2, h3, h4⟩
    · intro i j s n xr mr hij hi hj hss hso hocc hsamp
      have hjlt1 := lt_of_getElem?_snoc_ne_tw hj (hne_r_recv xr mr).symm
      have hilt1 : i < tr1.length := by omega
      rw [getElem?_snoc_lt_tw hilt1] at hi; rw [getElem?_snoc_lt_tw hjlt1] at hj
      rw [take_snoc_le_tw tr1 er (by omega)] at hss
      rw [take_snoc_le_tw tr1 er (by omega)] at hso
      rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr1 er (by omega)] at hocc
      have hjlt := hlt_tr_of_out s xr mr j hj hocc
      have hsamp1 := (rttSamplingPossible_append a tr1 [er] i j hjlt1).mp hsamp
      have hsamp0 := (rttSamplingPossible_append a tr [.received x m] i j hjlt).mp hsamp1
      obtain ⟨k, hik, hkre, tk, rk, hk⟩ := hNoRtt i j s n xr mr hij
        (by rw [← getElem?_snoc_lt_tw (x := Entry.received x m) (by omega)]; exact hi)
        (by rw [← getElem?_snoc_lt_tw (x := Entry.received x m) hjlt]; exact hj)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := i) (by omega)]; exact hss)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := j) (by omega)]; exact hso)
        (by rw [← take_snoc_le_tw tr (Entry.received x m) (k := j) (by omega),
              ← take_snoc_le_tw tr (Entry.received x m) (k := j + 1) (by omega)]; exact hocc) hsamp0
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      have hre0 : reactionEnd tr1 j = reactionEnd tr j :=
        reactionEnd_snoc_nonReaction_tw tr (.received x m) rfl hjlt
      refine ⟨k, hik, by rw [hre_tr1 j hjlt, hre0]; exact hkre, tk, rk, ?_⟩
      rw [getElem?_snoc_lt_tw (by omega)]
      show (tr ++ [Entry.received x m])[k]? = _
      rw [getElem?_snoc_lt_tw hklt]; exact hk
    · intro i ti hi hexp
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_tim ti).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi
      have hilt := hlt_tr_of_not_recv i (.timerExpired ti) hi (fun _ _ h => by cases h)
      rw [getElem?_snoc_lt_tw hilt] at hi
      rw [take_snoc_le_tw tr1 er (by omega), take_snoc_le_tw tr (.received x m) (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; simp [htr1_len]; omega
    · intro i ti hi _
      have hilt1 := lt_of_getElem?_snoc_ne_tw hi (hne_r_wire (.closed ti .timeout)).symm
      rw [getElem?_snoc_lt_tw hilt1] at hi; exact False.elim (hno_closed_tr1 i ti .timeout hi)
  have howed2 : owedReplies a (proj tr2) = [] := by
    rw [hproj2, hproj1, owedReplies_snoc_tw hph_sync, hact_rst]
  have hpab2 : pendingAbort a (proj tr2) = false := by
    rw [hproj2, hproj1]; exact pendingAbort_snoc_tw a (proj tr) x
  have hend2 : ended (proj tr2) = true := by
    rw [hproj2, hproj1]; exact ended_snoc_tw_reset hact_rst
  have hret2 : RetransmittedOnExpiry a tr2 := fun _ _ _ _ _ => Or.inr (Or.inr hend2)
  have hact2 : ActiveOpenSentOk net a tr2 := fun _ _ _ _ _ _ _ => Or.inr hend2
  exact ⟨het2, hno2, howed2, hpab2, hend2, hret2, hact2⟩

/-! ## Section 4: `HostReads` and `AckDeadlinesOkCalls` for `TIME-WAIT` arrivals -/

open TcpLayerTopRecoverable TcpProtoSpec.Lookup in
/-- Append a single `.received x m` event (`xTag`) onto the active incarnation of record `nm`
(staying in `csSnoc`, whether `ended` stays `false` or flips to `true` via `.reset`). -/
theorem hostReads_snoc_conn_received {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} (x : Tagged Message)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hxt : x.ev.time = some t)
    (hpair : TagOk c.pair x) (hnopen : x.ev.isOpen = false) (hcall : x.ev.openCall = none)
    (hevok : EvOk cs L (HostEv.conn nm x))
    (hnext : ended (TcpLayerTopRecoverable.extendLast c x.ev).toConn.proto = true →
      nextStart (TcpLayerTopRecoverable.extendLast c x.ev).toConn = .fresh)
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [TcpLayerTopRecoverable.extendLast c x.ev])
        (TcpLayerTopRecoverable.total pre + c.own.length + 1) (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (TcpLayerTopRecoverable.total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hok : (TcpLayerTopRecoverable.extendLast c x.ev).Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [TcpLayerTopRecoverable.extendLast c x.ev])) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm x])
      (TcpLayerTopRecoverable.csSnoc cs nm pre c x.ev) := by
  set c' := extendLast c x.ev with hc'
  set cs' := csSnoc cs nm pre c x.ev with hcs'
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c'] := by rw [hcs']; unfold csSnoc; simp only [↓reduceIte, hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csSnoc, h]
  have hnames : names (L ++ [HostEv.conn nm x]) = names L ++ [nm] := by
    rw [names_append]; rfl
  have hsub : ∀ n, subLog n (L ++ [HostEv.conn nm x]) =
      subLog n L ++ (if nm = n then [x] else []) := fun n => by
    rw [subLog_append, TcpLayerTopRecoverable.subLog_conn]
  -- the record's events and its logs' own events
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]
    simp [total]
  -- records held at prefixes of `L` are the same under `cs'`
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply stateOf_congr
      apply current_key_extend
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    intro i n
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply current_key_extend
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n := by
    intro i n
    have read (cs₀ : Nat → List (Inc Message)) :
        tsForNewAt cs₀ (L.take i) n =
          (((current (cs₀ n) (subLog n (L.take i)).length).map key).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      generalize current (cs₀ n) (subLog n (L.take i)).length = cur
      cases cur <;> rfl
    rw [read cs', read cs, hcurr i n]
  have htakeL : ∀ i, i ≤ L.length → (L ++ [HostEv.conn nm x]).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ [HostEv.conn nm x])[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ [HostEv.conn nm x])[i]? = some e → ¬ i < L.length →
      i = L.length ∧ e = HostEv.conn nm x := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega)] at he
    have : i - L.length < 1 := by
      have := (List.getElem?_eq_some_iff.1 he).1
      simpa using this
    have hi' : i = L.length := by omega
    subst hi'
    simp at he
    exact ⟨rfl, he.symm⟩
  refine ⟨?_, ?_⟩
  · -- every record's events are read by its logs
    intro n hn
    rw [hnames, List.mem_append] at hn
    by_cases hnn : n = nm
    · rw [hnn]
      rw [hsub, hcs'nm]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨c', [], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [c'], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        exact linked_congr_last c.toConn c'.toConn rfl rfl rfl none _ hR2
      · exact pairsLinked_congr_last c c' rfl rfl (by simp [c', extendLast]) pre hR3
      · intro d hd hdend
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_singleton, Option.some_or] at hd
        cases hd
        exact Or.inl (hnext hdend)
      · rw [List.map_append, hR6, List.map_append, List.map_append, List.flatten_append,
          List.flatten_append]
        simp [c', extendLast]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, by simp, ?_⟩
        intro a ha b hb ta tb hta htb
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        have hyL := mem_subLog hy
        have htb' : tb = t := by
          rw [hxt] at htb; exact (Option.some.inj htb).symm
        subst htb'
        exact ht _ hyL ta hta
      · intro k y hk
        by_cases hkl : k < (subLog nm L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_extend pre c x.ev k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c']) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk1 : k - (subLog nm L).length < 1 := by
            have := (List.getElem?_eq_some_iff.1 hk).1
            simpa using this
          have hkk : k = (subLog nm L).length := by omega
          subst hkk
          simp at hk
          subst hk
          refine ⟨c', ?_, hpair⟩
          rw [hlen]
          exact incAt_new pre c x.ev
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_singleton] at hd
          subst hd
          exact hok
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · simp at hn; exact absurd hn hnn
      rw [hsub, hcs'ne n hnn]
      have hne : ¬ nm = n := fun h => hnn h.symm
      simp only [hne, ↓reduceIte, List.append_nil]
      exact hrec n hnL
  · obtain ⟨hev, hopen, huniq, hact, hlistUniq, htoListen, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · -- `EvOk` of every event after the events before it
      intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]
        exact hev i e he
      · obtain ⟨rfl, rfl⟩ := hgetNew i e he hi
        rw [htakeL L.length (le_refl _), List.take_length]
        have hrecAt_L : ∀ n, recordAt cs' L n = recordAt cs L n := by
          intro n; simpa [List.take_length] using hrecAt L.length n
        have tsAt_L : ∀ n, tsForNewAt cs' L n = tsForNewAt cs L n :=
          fun n => by simpa using htsAt L.length n
        have currentAt_L : ∀ n, (current (cs' n) (subLog n L).length).map key =
            (current (cs n) (subLog n L).length).map key :=
          fun n => by simpa using hcurr L.length n
        rw [evOk_congr hrecAt_L tsAt_L currentAt_L]
        exact hevok
    · -- MUST-41
      intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [hgetL j (by omega)]
        exact hopen.1 i n y he hop j hj y'
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        rw [hla] at hcall
        simp [Ev.openCall] at hcall
    · -- MUST-42
      intro i t0 l la he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n
        rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk
          subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩
          rw [ha, hp]
          exact hrest
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        cases he'
    · -- distinct records hold distinct TCBs
      intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢
        rw [hrecAt] at hp₁ ⊢
        exact huniq i n₁ n₂ p hne hp₁
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at hp₁ ⊢
        have hsub_nm : (recordAt cs' (L ++ [HostEv.conn nm x]) nm).tcbs ⊆ (recordAt cs L nm).tcbs := by
          intro p hp
          unfold recordAt at hp ⊢
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L hnopen] at hp
          rw [hcs]
          simp only [↓reduceIte, List.length_append, List.length_singleton] at hp
          rw [hlen] at hp ⊢
          exact htcb p hp
        have hsame : ∀ n, n ≠ nm →
            recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn
          unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L hnopen]
          have hne : ¬ nm = n := fun h => hn h.symm
          simp [hne]
        have hold : ∀ n, ∀ q, q ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).tcbs →
            q ∈ (recordAt cs L n).tcbs := by
          intro n q hq
          by_cases hn : n = nm
          · rw [hn] at hq ⊢; exact hsub_nm hq
          · rw [hsame n hn] at hq; exact hq
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        intro hp₂
        by_cases h₂ : n₂ = nm
        · -- the record whose log grew holds no TCB it did not hold before
          exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
        · exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
    · -- an active OPEN takes no other record's TCB
      intro i n y t0 l b r p he hcall hp n' hn'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)] at hp ⊢
        rw [hrecAt]
        refine hact i n y t0 l b r p he hcall ?_ n' hn'
        rcases hp with hp | ⟨d, hd, hdp⟩
        · exact Or.inl hp
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn
            rw [hcs'nm] at hd
            rw [hcs]
            have hk : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hle := subLog_take_length_le n L i
              have hlt : (subLog n (L.take i)).length < (subLog n L).length := by
                have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                  rw [← subLog_append, List.take_append_drop]
                have hdrop : (L.drop i)[0]? = L[i]? := by simp
                rw [he] at hdrop
                have hmem : HostEv.conn n y ∈ L.drop i := List.mem_of_getElem? hdrop
                have hne : subLog n (L.drop i) ≠ [] := by
                  intro h0
                  have := subLog_of_mem hmem
                  rw [h0] at this; cases this
                rw [hsplit, List.length_append]
                have : 0 < (subLog n (L.drop i)).length := List.length_pos_of_ne_nil hne
                omega
              omega
            have hmap := incAt_pair_extend pre c x.ev _ hk
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd
            exact ⟨d, hd, hdp⟩
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        rename_i hcall'
        rw [hcall'] at hcall
        simp [Ev.openCall] at hcall
    · -- listener uniqueness
      intro i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at haw₁ haw₂
        rw [hrecAt] at haw₁ haw₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at haw₁ haw₂
        have hlist_sub_nm : (recordAt cs' (L ++ [HostEv.conn nm x]) nm).listening ⊆
            (recordAt cs L nm).listening := by
          intro aw haw
          unfold recordAt at haw ⊢
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L hnopen] at haw
          rw [hcs]
          simp only [↓reduceIte, List.length_append, List.length_singleton] at haw
          rw [hlen] at haw ⊢
          unfold stateOf at haw ⊢
          have hk' : total pre + c.own.length + 1 = total pre + c'.own.length := by
            simp [c', extendLast]; omega
          rw [hk', current_last c' pre] at haw
          rw [current_last c pre]
          simp only at haw ⊢
          rw [show c'.carried ++ c'.own = c'.log from rfl] at haw
          rw [show c.carried ++ c.own = c.log from rfl]
          have hlog_eq : c'.log = c.log ++ [x.ev] := by
            unfold Conn.log; simp [c', extendLast, List.append_assoc]
          have hpr_eq : proj (entries c'.log) = proj (entries c.log) ++ proj (entries [x.ev]) := by
            rw [hlog_eq, entries_append]; exact List.filterMap_append
          cases hend' : ended (proj (entries c'.log))
          · rw [hend'] at haw
            have hend : ended (proj (entries c.log)) = false := by
              cases h0 : ended (proj (entries c.log))
              · rfl
              · obtain ⟨_, -, -, htr'⟩ := hok
                have hv' : ValidTraceUntimed cfgOf secret _ tolPpm c'.agreed (proj (entries c'.log)) :=
                  htr'.2.2.2.2.1
                rw [hpr_eq] at hv'
                cases hq : proj (entries [x.ev]) with
                | nil => rw [hpr_eq, hq, List.append_nil, h0] at hend'; cases hend'
                | cons e0 tail0 =>
                  have htail0 : tail0 = [] := by
                    cases hxev : x.ev with
                    | entry en =>
                      rw [hxev] at hq
                      cases heq0 : en.event? with
                      | none => simp [entries, proj, heq0] at hq
                      | some ev0 => simp [entries, proj, heq0] at hq; exact hq.2
                    | dropped _ _ _ => rw [hxev] at hq; simp [entries, proj] at hq
                    | reset _ _ _ => rw [hxev] at hq; simp [entries, proj] at hq; cases hq
                  subst htail0
                  rw [hq] at hv'
                  have hev0 := hv'.2.2.2.2.2.2.2.2.2.2 (proj (entries c.log), e0)
                    (by rw [Uniq.withPrefix_snoc]; simp)
                  have he2 := hev0.2.1
                  rw [h0] at he2; cases he2
            rw [hend]
            cases hph' : phase c'.agreed (proj (entries c'.log)) == .start
            · rw [hph'] at haw; simp at haw
            · rw [hph'] at haw
              have hph : (phase c.agreed (proj (entries c.log)) == .start) = true := by
                have hst' : phase c.agreed (proj (entries c.log) ++ proj (entries [x.ev])) = .start := by
                  have := beq_iff_eq.mp hph'
                  rwa [hpr_eq] at this
                rw [beq_iff_eq]
                have hno_ps_all : (peerSyn (proj (entries c.log) ++ proj (entries [x.ev]))).isSome = false := by
                  unfold phase at hst'
                  cases hp1 : (peerSyn (proj (entries c.log) ++ proj (entries [x.ev]))).isSome
                  · rfl
                  · rw [hp1] at hst'
                    split at hst' <;> cases hst'
                have hno_os_all : (ourSyns (proj (entries c.log) ++ proj (entries [x.ev]))).isEmpty = true := by
                  unfold phase at hst'
                  cases ho1 : (ourSyns (proj (entries c.log) ++ proj (entries [x.ev]))).isEmpty
                  · simp [ho1, hno_ps_all] at hst'
                    split at hst' <;> cases hst'
                  · rfl
                have hno_ps : (peerSyn (proj (entries c.log))).isSome = false := by
                  cases hp0 : (peerSyn (proj (entries c.log))).isSome
                  · rfl
                  · unfold peerSyn rxs at hp0 hno_ps_all
                    rw [List.filterMap_append, List.find?_append] at hno_ps_all
                    cases hf0 : (List.filterMap Event.rx? (proj (entries c.log))).find?
                        (fun x => x.seg.isSyn && x.d.action == RxAction.process) with
                    | none => rw [hf0] at hp0; cases hp0
                    | some _ => rw [hf0] at hno_ps_all; cases hno_ps_all
                have hno_os : (ourSyns (proj (entries c.log))).isEmpty = true := by
                  cases ho0 : (ourSyns (proj (entries c.log))).isEmpty
                  · have hne0 : ourSyns (proj (entries c.log)) ≠ [] := by
                      intro hz; rw [hz] at ho0; cases ho0
                    obtain ⟨s0, _, hs0⟩ := List.exists_cons_of_ne_nil hne0
                    have hs0_mem : s0 ∈ ourSyns (proj (entries c.log)) := by rw [hs0]; exact List.mem_cons_self
                    have hs1_mem : s0 ∈ ourSyns (proj (entries c.log) ++ proj (entries [x.ev])) := by
                      unfold ourSyns txs at hs0_mem ⊢
                      simp only [List.mem_filter, List.mem_map, List.mem_filterMap] at hs0_mem ⊢
                      obtain ⟨⟨tx0, ⟨e0, he0, htx⟩, rfl⟩, hsyn⟩ := hs0_mem
                      exact ⟨⟨tx0, ⟨e0, List.mem_append_left _ he0, htx⟩, rfl⟩, hsyn⟩
                    cases h1 : ourSyns (proj (entries c.log) ++ proj (entries [x.ev])) with
                    | nil => rw [h1] at hs1_mem; cases hs1_mem
                    | cons _ _ => rw [h1] at hno_os_all; cases hno_os_all
                  · rfl
                have hno_est : established c.agreed (proj (entries c.log)) = false := by
                  unfold established
                  cases he0 : (peerSyn (proj (entries c.log)))
                  · simp
                  · rw [he0] at hno_ps; cases hno_ps
                unfold phase
                simp [hno_est, hno_ps, hno_os]
              rw [hph]
              cases hli' : listens c'.log
              · rw [hli'] at haw
                simp only [Bool.false_eq_true, ↓reduceIte] at haw
                by_cases hact' : activeOpen c'.log <;> simp [hact'] at haw
              · rw [hli'] at haw
                have hli : listens c.log = true := by
                  rw [hlog_eq] at hli'
                  have hli_eq : listens (c.log ++ [x.ev]) = listens c.log := by
                    unfold listens lastCall
                    congr 1
                    rw [entries_append, List.reverse_append, List.filterMap_append]
                    cases hxev : x.ev with
                    | entry en =>
                      cases en with
                      | user t0 uc =>
                        cases uc with
                        | openPassive _ => rw [hxev] at hnopen; cases hnopen
                        | openActive _ _ _ => rw [hxev] at hnopen; cases hnopen
                        | _ => simp [entries]
                      | _ => simp [entries]
                    | dropped _ _ _ | reset _ _ _ => simp [entries]
                  rwa [hli_eq] at hli'
                rw [hli]
                exact haw
          · rw [hend'] at haw; simp at haw
        have hsame : ∀ n, n ≠ nm →
            recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn
          unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L hnopen]
          have hne : ¬ nm = n := fun h => hn h.symm
          simp [hne]
        have hold : ∀ n, ∀ aw, aw ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).listening →
            aw ∈ (recordAt cs L n).listening := by
          intro n aw haw
          by_cases hn : n = nm
          · rw [hn] at haw ⊢; exact hlist_sub_nm haw
          · rw [hsame n hn] at haw; exact haw
        have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
        rw [List.take_length] at hu
        exact hu (hold n₁ aw₁ haw₁) (hold n₂ aw₂ haw₂)
    · -- `ToListenOk`
      intro n hn idx d hget hend hns
      have hnL : n ∈ names L := by
        rw [hnames, List.mem_append, List.mem_singleton] at hn
        rcases hn with h | rfl
        · exact h
        · exact hnm
      have hrec_n := hrec n hnL
      have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n L).length →
          ((∃ aw, awaitsAt n (hostPrefixAt n (L ++ [HostEv.conn nm x]) k) = some aw ∧
            otherListenerAt cs' (hostPrefixAt n (L ++ [HostEv.conn nm x]) k) n aw) ↔
          (∃ aw, awaitsAt n (hostPrefixAt n L k) = some aw ∧
            otherListenerAt cs (hostPrefixAt n L k) n aw)) := by
        intro k hk1 hkle
        rw [hostPrefixAt_append_left n L [HostEv.conn nm x] k hk1 hkle]
        obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n L k
        rw [htk]
        constructor
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrecAt m nm'], hov⟩
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrecAt m nm'], hov⟩
      by_cases heqn : n = nm
      · subst heqn
        rw [hcs'nm] at hget ⊢
        by_cases hidx : idx < pre.length
        · have hget_old : (cs n)[idx]? = some d := by
            rw [hcs, List.getElem?_append_left hidx]
            rwa [List.getElem?_append_left hidx] at hget
          have htake_eq : (pre ++ [c']).take (idx + 1) = (cs n).take (idx + 1) := by
            rw [hcs, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤ (subLog n L).length := by
            rw [foldl_own_length_eq, Nat.zero_add, hlen, hcs, List.take_append_of_le_length (by omega)]
            have : ((pre.take (idx + 1)).map fun y => y.own).flatten.length ≤
                (pre.map fun y => y.own).flatten.length := by
              conv_rhs => rw [← List.take_append_drop (idx + 1) pre]
              simp only [List.map_append, List.flatten_append, List.length_append]
              omega
            have htot : (pre.map fun y => y.own).flatten.length = total pre := by simp [total]
            omega
          have h0 := htoListen n hnL idx d hget_old hend hns
          have hbe := hblocked_eq _ hk1 hkle
          rw [htake_eq]
          by_cases hnext_lt : idx + 1 < pre.length
          · have h1 : (pre ++ [c'])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [c'])[idx + 1]? = some c' := by
              rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (cs n)[idx + 1]? = some c := by
              rw [hcs, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            rw [h1]; rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx = pre.length := by
            have hlt := (List.getElem?_eq_some_iff.mp hget).1
            simp only [List.length_append, List.length_singleton] at hlt
            omega
          subst hidx_eq
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          have hfr := hnext hend
          rw [hfr] at hns; cases hns
      · rw [hcs'ne n heqn] at hget ⊢
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤ (subLog n L).length := by
          rw [foldl_own_length_eq, Nat.zero_add]
          have hm := congrArg List.length hrec_n.2.2.2.2.2.1
          simp only [List.length_map] at hm
          rw [hm]
          conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
          simp only [List.map_append, List.flatten_append, List.length_append]
          omega
        have h0 := htoListen n hnL idx d hget hend hns
        have hbe := hblocked_eq _ hk1 hkle
        cases h2 : (cs n)[idx + 1]? with
        | none => rw [h2] at h0; exact hbe.mpr h0
        | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · -- host-wide times
      rw [List.pairwise_append]
      refine ⟨htime, by simp, ?_⟩
      intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb
      subst hb
      have htb' : tb = t := by
        simp only [HostEv.time] at htb
        rw [hxt] at htb; exact (Option.some.inj htb).symm
      subst htb'
      exact ht a ha ta hta

theorem ack_and_fin_snoc_tw_stay {Message : Type}
    {l es : List (CallsEv Message)} {nm : Nat} {a : Agreed} {p : List Event}
    {rs : ReceiveState} {x : Rx} {t : Nat}
    (hack : AckDeadlinesOkCalls l nm a p)
    (hlive : ∀ idx rx, p[idx]? = some (Event.received rx) →
      needsAck a (p.take idx) rx = true →
      (∃ k tx, idx < k ∧ p[k]? = some (Event.sent tx) ∧
        (tx.t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx) ∧
        acksRx a (p.take idx) rx tx = true) ∨
      t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx)
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true)
    (hxt : x.t = t) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ [Event.received x]) ∧
    (∀ idx rx, (p ++ [Event.received x])[idx]? = some (Event.received rx) →
      needsAck a ((p ++ [Event.received x]).take idx) rx = true →
      (∃ k tx, idx < k ∧ (p ++ [Event.received x])[k]? = some (Event.sent tx) ∧
        (tx.t < rx.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) nm rx) ∧
        acksRx a ((p ++ [Event.received x]).take idx) rx tx = true) ∨
      t < rx.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) nm rx) := by
  constructor
  · intro i j rx hij hri hna hej
    have hilt : i < p.length := by
      have hi_le : i < p.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hri).1; simp at this; omega
      by_cases hieq : i = p.length
      · subst hieq
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq, Event.received.injEq] at hri
        subst hri
        rw [List.take_append_of_le_length (le_refl _), List.take_length,
          needsAck_tw_false hrs hdone] at hna
        cases hna
      · omega
    rw [List.getElem?_append_left hilt] at hri
    rw [List.take_append_of_le_length (le_of_lt hilt)] at hna ⊢
    by_cases hjlt : j < p.length
    · rcases hej with ⟨ev, hev, hle⟩
      rw [List.getElem?_append_left hjlt] at hev
      rcases hack i j rx hij hri hna ⟨ev, hev, hle⟩ with ⟨k, tx, hik, hkj, hk, htm, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rwa [List.getElem?_append_left (by omega)], htm, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · rcases hej with ⟨ev, hev, hle⟩
      have hjeq : j = p.length := by
        have := (List.getElem?_eq_some_iff.mp hev).1; simp at this; omega
      subst hjeq
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hev
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hev
      subst hev
      have hle' : rx.t + ackDelayMs ≤ t := by simpa [Event.time, hxt] using hle
      rcases hlive i rx hri hna with ⟨k, tx, hik, hk, htm, hacks⟩ | hlt_t | hdef
      · have hklt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
        rcases htm with hlt_tx | hdef
        · exact Or.inl ⟨k, tx, hik, hklt, by rwa [List.getElem?_append_left hklt], hlt_tx, hacks⟩
        · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
      · omega
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
  · intro idx rx hri hna
    have hilt : idx < p.length := by
      have hi_le : idx < p.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hri).1; simp at this; omega
      by_cases hieq : idx = p.length
      · subst hieq
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq, Event.received.injEq] at hri
        subst hri
        rw [List.take_append_of_le_length (le_refl _), List.take_length,
          needsAck_tw_false hrs hdone] at hna
        cases hna
      · omega
    rw [List.getElem?_append_left hilt] at hri
    rw [List.take_append_of_le_length (le_of_lt hilt)] at hna ⊢
    rcases hlive idx rx hri hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
    · have hklt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
      exact Or.inl ⟨k, tx, hik, by rwa [List.getElem?_append_left hklt],
        htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
    · exact Or.inr (Or.inl hlt_t)
    · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))

theorem ack_and_fin_snoc_tw_reset {Message : Type}
    {l es : List (CallsEv Message)} {nm : Nat} {a : Agreed} {p : List Event}
    {rs : ReceiveState} {x : Rx} {t : Nat}
    (hack : AckDeadlinesOkCalls l nm a p)
    (hlive : ∀ idx rx, p[idx]? = some (Event.received rx) →
      needsAck a (p.take idx) rx = true →
      (∃ k tx, idx < k ∧ p[k]? = some (Event.sent tx) ∧
        (tx.t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx) ∧
        acksRx a (p.take idx) rx tx = true) ∨
      t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx)
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true)
    (hxt : x.t = t) (hend : ended (p ++ [Event.received x]) = true) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ [Event.received x]) ∧
    FinishedAckOkCalls (l ++ es) nm a (p ++ [Event.received x]) := by
  have h1 := (ack_and_fin_snoc_tw_stay (es := es) (x := x) hack hlive hrs hdone hxt).1
  refine ⟨h1, fun idx rx hri hna => ?_⟩
  have hilt : idx < p.length := by
    have hi_le : idx < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hri).1; simp at this; omega
    by_cases hieq : idx = p.length
    · subst hieq
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq, Event.received.injEq] at hri
      subst hri
      rw [List.take_append_of_le_length (le_refl _), List.take_length,
        needsAck_tw_false hrs hdone] at hna
      cases hna
    · omega
  rw [List.getElem?_append_left hilt] at hri
  rw [List.take_append_of_le_length (le_of_lt hilt)] at hna ⊢
  rcases hlive idx rx hri hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
  · have hklt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
    exact Or.inl ⟨k, tx, hik, by rwa [List.getElem?_append_left hklt],
      htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
  · right
    refine ⟨p.length, Event.received x, hilt, by simp, Or.inl ?_, ?_⟩
    · rw [Event.time, hxt]; exact hlt_t
    · rw [List.take_of_length_le (by simp)]; exact hend
  · right
    refine ⟨p.length, Event.received x, hilt, by simp,
      Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef), ?_⟩
    rw [List.take_of_length_le (by simp)]; exact hend

end TcpLayerTopCloseArriveTwRfc
