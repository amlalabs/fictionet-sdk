import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc
import TcpProtoSpec.Progress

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

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveTwRfcSentAcks`: SentAcksBounded: InWindowOk, effectiveRcvWnd and its preservation
- `TcpLayerTopCloseArriveTwRfcState`: the protocol state a non-reopen TIME-WAIT arrival keeps
- `TcpLayerTopCloseArriveTwRfcValidTrace`: ValidTraceUntimed and agreedOk after a TIME-WAIT arrival
- `TcpLayerTopCloseArriveTwRfcEndpointCore`: the shared helpers and the core of EndpointTraceUntimed on tr ++ [.received x m]
- `TcpLayerTopCloseArriveTwRfcEndpointStay`: EndpointTraceUntimed when the row stays in TIME-WAIT
- `TcpLayerTopCloseArriveTwRfcEndpointReset`: EndpointTraceUntimed when the arrival resets the row
- `TcpLayerTopCloseArriveTwRfcHostReads`: HostReads after a received entry on a connection
- `TcpLayerTopCloseArriveTwRfcAckFin`: AckDeadlinesOkCalls and the FIN after a TIME-WAIT stay or reset
-/

/-! # TcpLayerTopCloseArriveTwRfc: SentAcksBounded: InWindowOk, effectiveRcvWnd and its preservation -/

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

theorem lt32_iff_sub_pos_lt (a b : UInt32) :
    lt32 a b = true ↔ 0 < (b - a).toNat ∧ (b - a).toNat < 2 ^ 31 := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp [Bool.and_eq_true, decide_eq_true_eq]

theorem le32_iff_sub_lt (a b : UInt32) :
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

theorem lt32_irrefl (a : UInt32) : lt32 a a = false := by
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

theorem withPrefix_snoc_tw (p : List Event) (e : Event) :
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

end TcpLayerTopCloseArriveTwRfc
