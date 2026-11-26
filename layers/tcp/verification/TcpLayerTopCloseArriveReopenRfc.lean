import TcpLayerTopCloseArriveRfc
import TcpLayerTopDataRfc
import TcpLayerTopDataRfcRx
import TcpLayerTopHandshakeUserTrace

/-! # Pure `TcpProtoSpec` endpoint lemmas for RFC 6191 §2 `TIME-WAIT` reopen (Phase 3)

Zero Aeneas/Rust dependence. Provides:
* `peerFinSeq_eq_rcvNxt_sub_one`: on any valid protocol trace `p` with
  `receiveState a p = some rs` and `rs.finDone = true`, `peerFinSeq a p = some (rs.next - 1)`.
* `validTraceUntimed_snoc_reopen`: `ValidTraceUntimed` across `p ++ [.received x]`
  when `x.d.action = .reopen` in `TIME-WAIT`.
* `endpoint_snoc_reopen_old`: `EndpointTraceUntimed`, `NoPendingEndpointObligations`,
  `owedReplies = []`, `pendingAbort = false`, `ended = true`, `RetransmittedOnExpiry`,
  and `ActiveOpenSentOk` on the ended `TIME-WAIT` incarnation `tr ++ [.received x m]`.
* `endpoint_singleton_reopen_new`: `EndpointTraceUntimed`, `NoPendingEndpointObligations`,
  `owedReplies = [.synAck]`, `ended = false`, `awaitingRstClose = false`,
  `pendingAbort = false`, `phase = .synReceived`, `established = false`,
  `ourSyns = []`, `peerSyn = some y`, and `receiveState` on the fresh reopened
  incarnation `[.received y m]`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeReclaim TcpLayerTopCloseUserRfc TcpLayerTopCloseArriveRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveReopenRfc

/-! ## `peerFinSeq` equals `rs.next - 1` whenever `rs.finDone = true` -/

private theorem lt32_iff_sub_pos_lt (a b : UInt32) :
    lt32 a b = true ↔ 0 < (b - a).toNat ∧ (b - a).toNat < 2 ^ 31 := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp [Bool.and_eq_true, decide_eq_true_eq]

private theorem uint32_sub_add_eq_sub_sub (a b c : UInt32) : a - (b + c) = a - b - c := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  have := a.toBitVec.isLt; have := b.toBitVec.isLt; have := c.toBitVec.isLt
  omega

private theorem uint32_add_sub_cancel_right (a b : UInt32) : a + b - b = a := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  have := a.toBitVec.isLt; have := b.toBitVec.isLt
  omega

private theorem uint32_add_sub_cancel_left (a b : UInt32) : a + b - a = b := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  have := a.toBitVec.isLt; have := b.toBitVec.isLt
  omega

private theorem uint32_add_sub_assoc (a b c : UInt32) : a + (b - c) = a + b - c := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  have := a.toBitVec.isLt; have := b.toBitVec.isLt; have := c.toBitVec.isLt
  omega

private theorem uint32_eq_of_sub_toNat_eq_zero {a b : UInt32} (h : (b - a).toNat = 0) : a = b := by
  have hba : b - a = 0 :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  calc a = 0 + a := (UInt32.zero_add a).symm
    _ = (b - a) + a := by rw [hba]
    _ = b := UInt32.sub_add_cancel b a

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
      exact heq (uint32_eq_of_sub_toNat_eq_zero (by omega))

private theorem le32_succ_self_false (f : UInt32) : le32 (f + 1) f = false := by
  cases h : le32 (f + 1) f
  · rfl
  · exfalso
    have hlt := (le32_iff_sub_lt (f + 1) f).mp h
    have hsub : f - (f + 1) = (0 - 1 : UInt32) := by
      rw [uint32_sub_add_eq_sub_sub, UInt32.sub_self]
    rw [hsub] at hlt
    have hv : (0 - 1 : UInt32).toNat = 2 ^ 32 - 1 := by decide
    omega

private theorem lt32_self_succ (f : UInt32) : lt32 f (f + 1) = true := by
  rw [lt32_iff_sub_pos_lt]
  have hsub : (f + 1) - f = 1 := by
    rw [UInt32.add_comm, uint32_add_sub_cancel_right]
  rw [hsub]; decide

private theorem le32_not_lt32 {a b : UInt32} (h : le32 a b = true) : lt32 b a = false := by
  cases hlt : lt32 b a
  · rfl
  · exfalso
    have h1 := (le32_iff_sub_lt a b).mp h
    have ⟨h2a, h2b⟩ := (lt32_iff_sub_pos_lt b a).mp hlt
    have hne : a ≠ b := by
      intro heq; subst heq; simp [UInt32.sub_self] at h2a
    have hpos : 0 < (b - a).toNat := by
      by_contra h0
      exact hne (uint32_eq_of_sub_toNat_eq_zero (by omega))
    have hadd : (b - a) + (a - b) = 0 := by
      calc (b - a) + (a - b) = ((b - a) + a) - b := uint32_add_sub_assoc (b - a) a b
        _ = b - b := by rw [UInt32.sub_add_cancel]
        _ = 0 := UInt32.sub_self b
    have htn := congrArg UInt32.toNat hadd
    rw [UInt32.toNat_add] at htn
    change ((b - a).toNat + (a - b).toNat) % 2 ^ 32 = 0 at htn
    omega

private theorem le32_add_one_of_lt {a b : UInt32} (hle : le32 a b = true) (hne : a ≠ b) :
    le32 (a + 1) b = true := by
  rw [le32_iff_sub_lt] at hle ⊢
  have hpos : 0 < (b - a).toNat := by
    by_contra h0
    exact hne (uint32_eq_of_sub_toNat_eq_zero (by omega))
  have hsub : b - (a + 1) = (b - a) - 1 := uint32_sub_add_eq_sub_sub b a 1
  rw [hsub]
  have htn : ((b - a) - 1).toNat = (b - a).toNat - 1 := by
    have hpos' : 0 < (b - a).toBitVec.toNat := hpos
    have hlt := (b - a).toBitVec.isLt
    change ((b - a).toBitVec - 1#32).toNat = (b - a).toBitVec.toNat - 1
    rw [BitVec.toNat_sub]
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [h1]; omega
  omega

private theorem consumePositions_fin_inv (qs : List UInt32) (f : UInt32)
    (hqs : ∀ y ∈ qs, le32 y f = true) :
    ∀ (fuel : Nat) (cur : UInt32), le32 cur f = true →
      let n := consumePositions fuel cur qs
      (lt32 f n = true → f = n - 1) ∧
      (lt32 f n = false → le32 n f = true)
  | 0, cur, hle => by
    simp only [consumePositions]
    exact ⟨fun hlt => absurd hlt (by rw [le32_not_lt32 hle]; decide), fun _ => hle⟩
  | fuel + 1, cur, hle => by
    simp only [consumePositions]
    by_cases hc : qs.contains cur = true
    · simp only [hc, ↓reduceIte]
      by_cases heq : cur = f
      · subst heq
        have hnot : qs.contains (cur + 1) = false := by
          cases h0 : qs.contains (cur + 1)
          · rfl
          · exfalso
            have hmem : cur + 1 ∈ qs := List.mem_of_elem_eq_true h0
            have h1 := hqs (cur + 1) hmem
            rw [le32_succ_self_false] at h1; cases h1
        have hstop : consumePositions fuel (cur + 1) qs = cur + 1 := by
          cases fuel with
          | zero => rfl
          | succ fuel' => unfold consumePositions; rw [hnot]; rfl
        rw [hstop]
        exact ⟨fun _ => (uint32_add_sub_cancel_right cur 1).symm,
          fun hlt => absurd (lt32_self_succ cur) (by rw [hlt]; decide)⟩
      · exact consumePositions_fin_inv qs f hqs fuel (cur + 1) (le32_add_one_of_lt hle heq)
    · have hcf : qs.contains cur = false := by cases h0 : qs.contains cur <;> simp_all
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun hlt => absurd hlt (by rw [le32_not_lt32 hle]; decide), fun _ => hle⟩

private def FinInv : Option ReceiveState → Prop
  | none => True
  | some rs =>
    (rs.finDone = true → rs.fin = some (rs.next - 1)) ∧
    (rs.finDone = false → ∀ f, rs.fin = some f → le32 rs.next f = true)

private theorem withPrefix_take_snoc (p : List Event) (k : Nat) (e : Event)
    (hk : p[k]? = some e) : (p.take k, e) ∈ withPrefix p := by
  suffices ∀ acc xs j, xs[j]? = some e → (acc ++ xs.take j, e) ∈ withPrefixAux acc xs from
    this [] p k hk
  intro acc xs
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro j hj
    cases j with
    | zero => simp at hj; subst hj; simp [withPrefixAux]
    | succ j' =>
      simp only [List.getElem?_cons_succ] at hj
      simp only [withPrefixAux, List.mem_cons, List.take_succ_cons]
      right; simpa [List.append_assoc] using ih (acc ++ [a]) j' hj

private theorem receiveState_finInv {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p) :
    FinInv (receiveState a p) := by
  have hEvs := hvu.2.2.2.2.2.2.2.2.2.2
  have haux : ∀ (n : Nat), n ≤ p.length → FinInv (receiveState a (p.take n)) := by
    intro n
    induction n with
    | zero => intro _; simp [receiveState, withPrefix, withPrefixAux, FinInv]
    | succ n ih =>
      intro hn
      have hlt : n < p.length := by omega
      obtain ⟨e, he⟩ : ∃ e, p[n]? = some e := ⟨p[n]'hlt, List.getElem?_eq_getElem hlt⟩
      have htk : p.take (n + 1) = p.take n ++ [e] := by
        rw [List.take_add_one, he, Option.toList_some]
      rw [htk]
      have hih := ih (by omega)
      have hevOk := hEvs (p.take n, e) (withPrefix_take_snoc p n e he)
      unfold receiveState at hih ⊢
      rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (withPrefix (p.take n)).foldl (receiveStep a) none with hst
      cases e with
      | received r =>
        have hrecv := hevOk.2.2.2.2.2.2
        unfold receiveStep receiveArrival
        by_cases htk_r : r.taken = true
        · simp only [htk_r, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          set old := st.getD { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }
          have hold_inv : FinInv (some old) := by
            cases hst0 : st with
            | none => simp [old, hst0, FinInv]
            | some rs => rw [hst0] at hih; simpa [old, hst0] using hih
          by_cases hdone : old.finDone = true
          · simp only [hdone, ↓reduceIte, Option.map_some, FinInv]
            have hfilt : old.fin.filter (fun f => true || r.d.queued.contains f) = old.fin := by
              cases old.fin <;> rfl
            refine ⟨fun _ => by rw [hfilt]; exact hold_inv.1 hdone,
              fun hf => by cases hf⟩
          · have hdone_f : old.finDone = false := by cases h0 : old.finDone <;> simp_all
            simp only [hdone_f, Bool.false_eq_true, ↓reduceIte, Option.map_some, FinInv]
            set added := receivePositions a (p.take n) r
            set fin :=
              if r.seg.header.flags.fin && added.contains (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) then
                let newF := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
                match old.fin with
                | some f => some (if lt32 newF f then newF else f)
                | none => some newF
              else old.fin
            set qs := (old.queued ++ added).filter fun y =>
              le32 old.next y && (match fin with | none => true | some f => le32 y f)
            set ready := established a (p.take n ++ [.received r])
            set nxt := if ready then consumePositions qs.length old.next qs else old.next
            have hfin_le : ∀ f, fin = some f → le32 old.next f = true := by
              intro f hf
              dsimp only [fin] at hf
              split at hf
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                have hnew_mem : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) ∈ added :=
                  List.mem_of_elem_eq_true hcond.2
                have hnew_le : le32 old.next (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) = true := by
                  unfold added receivePositions at hnew_mem
                  have ⟨hmem_rng, hpred⟩ := List.mem_filter.mp hnew_mem
                  by_cases hps : (peerSyn (p.take n)).isNone = true
                  · simp only [hps, ↓reduceIte] at hpred
                    have hst_none : st = none := by
                      have hps_none : peerSyn (p.take n) = none := Option.isNone_iff_eq_none.mp hps
                      have hno_rx : ∀ rs0, receiveState a (p.take n) = some rs0 → (peerSyn (p.take n)).isSome = true := by
                        -- When `peerSyn` is none, `synced = false`, and `r` on `old` is only taken if `isSyn ∧ action = .process`,
                        -- which would make `peerSyn` some!
                        intro rs0 hrs0
                        have haux2 : ∀ (m : Nat), m ≤ n →
                            (peerSyn (p.take m)).isNone = true → receiveState a (p.take m) = none := by
                          intro m
                          induction m with
                          | zero => intro _ _; rfl
                          | succ m ihm =>
                            intro hm hps_m
                            have hltm : m < p.length := by omega
                            obtain ⟨em, hem⟩ : ∃ em, p[m]? = some em := ⟨p[m]'hltm, List.getElem?_eq_getElem hltm⟩
                            have htkm : p.take (m + 1) = p.take m ++ [em] := by
                              rw [List.take_add_one, hem, Option.toList_some]
                            have hps_prev : (peerSyn (p.take m)).isNone = true := by
                              rw [htkm] at hps_m
                              unfold peerSyn at hps_m ⊢
                              rw [show rxs (p.take m ++ [em]) = rxs (p.take m) ++ rxs [em] by
                                simp [rxs, List.filterMap_append, Event.rx?]] at hps_m
                              rw [List.find?_append] at hps_m
                              cases h1 : (rxs (p.take m)).find? _ with
                              | none => rfl
                              | some _ => simp [h1] at hps_m
                            have hprev_none := ihm (by omega) hps_prev
                            rw [htkm]; unfold receiveState; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
                            have h1 : (withPrefix (p.take m)).foldl (receiveStep a) none = none := hprev_none
                            rw [h1]
                            cases em with
                            | received rm =>
                              have hevM := hEvs (p.take m, .received rm) (withPrefix_take_snoc p m (.received rm) hem)
                              have hrm_act := hevM.2.2.2.2.2.2
                              by_cases hrm_tk : rm.taken = true
                              · exfalso
                                have hrm_proc : rm.d.action = .process := by
                                  unfold Rx.taken at hrm_tk; exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hrm_tk).2
                                have hrm_syn : rm.seg.isSyn = true := by
                                  have hps0 : peerSyn (p.take m) = none := Option.isNone_iff_eq_none.mp hps_prev
                                  have hest0 : established a (p.take m) = false := by unfold established; rw [hps0]; rfl
                                  have hph : phase a (p.take m) = .start ∨ phase a (p.take m) = .synSent := by
                                    unfold phase; rw [hest0, hps0]
                                    by_cases h0 : (ourSyns (p.take m)).isEmpty = true <;> simp [h0]
                                  have hdis : (discardsSyn rm.arrival || (rm.seg.header.flags.syn && net.localGroup)) = false := by
                                    cases h0 : (discardsSyn rm.arrival || (rm.seg.header.flags.syn && net.localGroup))
                                    · rfl
                                    · have := hrm_act.2.2.2.2.2.2.2.1; rw [h0] at this; simp only [↓reduceIte] at this
                                      rw [hrm_proc] at this; cases this
                                  have hact := hrm_act.2.2.2.2.2.2.2.1
                                  rw [hdis] at hact; simp only [Bool.false_eq_true, ↓reduceIte] at hact
                                  unfold ActionOk at hact
                                  dsimp only at hact
                                  rcases hph with hph | hph
                                  · rw [hph] at hact
                                    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hact
                                    rw [hrm_proc] at hact
                                    unfold Segment.isSyn
                                    cases ha : rm.seg.header.flags.ack <;> cases hr : rm.seg.header.flags.rst <;>
                                      cases hs : rm.seg.header.flags.syn <;> simp [ha, hr, hs] at hact ⊢
                                  · rw [hph] at hact
                                    by_cases hc1 : ((Phase.synSent != Phase.start && rm.seg.header.flags.rst &&
                                        !rstEchoAccepted (cfgOf secret) a (p.take m) rm) = true)
                                    · simp only [hc1, ↓reduceIte] at hact; rw [hrm_proc] at hact; cases hact
                                    · simp only [hc1, ↓reduceIte] at hact
                                      by_cases hc2 : (rm.seg.header.flags.ack = true ∧
                                          (le32 rm.seg.header.ack ((sndState a (p.take m)).iss.getD 0) = true ∨
                                            lt32 (sndState a (p.take m)).nxt rm.seg.header.ack = true))
                                      · simp only [hc2, ↓reduceIte] at hact
                                        rw [hrm_proc] at hact
                                        cases hrf : rm.seg.header.flags.rst <;> simp [hrf] at hact
                                      · simp only [hc2, ↓reduceIte] at hact
                                        by_cases hc3 : rm.seg.header.flags.rst = true
                                        · simp only [hc3, ↓reduceIte] at hact
                                          rw [hrm_proc] at hact
                                          cases haf : rm.seg.header.flags.ack <;> simp [haf] at hact
                                        · simp only [hc3, ↓reduceIte] at hact
                                          by_cases hc4 : rm.seg.header.flags.syn = true
                                          · exact hc4
                                          · simp only [hc4, ↓reduceIte] at hact; rw [hrm_proc] at hact; cases hact
                                rw [htkm] at hps_m
                                unfold peerSyn at hps_m
                                rw [show rxs (p.take m ++ [.received rm]) = rxs (p.take m) ++ [rm] by
                                  simp [rxs, List.filterMap_append, Event.rx?]] at hps_m
                                rw [List.find?_append] at hps_m
                                have hps0 : (rxs (p.take m)).find? (fun r => r.seg.isSyn && r.d.action == .process) = none :=
                                  Option.isNone_iff_eq_none.mp hps_prev
                                rw [hps0] at hps_m; simp [hrm_syn, hrm_proc] at hps_m
                              · simp [receiveStep, receiveArrival, hrm_tk]
                            | sent _ => rfl
                            | _ => rfl
                        rw [haux2 n (le_refl _) hps] at hrs0; cases hrs0
                      cases hst0 : st with
                      | none => rfl
                      | some rs0 =>
                        have := hno_rx rs0 hst0; rw [Option.isNone_iff_eq_none.mp hps] at this; cases this
                    have hold_nxt : old.next = r.seg.header.seq + 1 := by simp [old, hst_none]
                    rw [hold_nxt]
                    have hseg_len : r.seg.segLen ≤ 65537 := by
                      have hrc := hrecv.1
                      unfold Received at hrc
                      have hmax : r.bytes.length ≤ maxSegmentLen net := hrc.2.1
                      have hmax65 : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
                      have hdlen : r.seg.data.length ≤ r.bytes.length := by
                        rw [hrc.2.2.2.2.2.2.1]; unfold payload; simp [List.length_drop]
                      unfold Segment.segLen
                      cases r.seg.header.flags.syn <;> cases r.seg.header.flags.fin <;> simp <;> omega
                    have hge2 : 1 ≤ r.seg.segLen - 1 := by
                      by_contra h0
                      have h1 : r.seg.segLen - 1 = 0 := by omega
                      rw [h1] at hpred; simp at hpred
                    rw [le32_iff_sub_lt]
                    have hsub : (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) - (r.seg.header.seq + 1) =
                        UInt32.ofNat (r.seg.segLen - 2) := by
                      have heq1 : UInt32.ofNat (r.seg.segLen - 1) = 1 + UInt32.ofNat (r.seg.segLen - 2) := by
                        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                        simp only [UInt32.toBitVec_add, BitVec.toNat_add, UInt32.ofNat, BitVec.toNat_ofNat]
                        change (r.seg.segLen - 1) % 2 ^ 32 = (1 + (r.seg.segLen - 2) % 2 ^ 32) % 2 ^ 32
                        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                      rw [heq1, ← UInt32.add_assoc, uint32_add_sub_cancel_left]
                    rw [hsub]
                    simp only [UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat]
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  · have hps_f : (peerSyn (p.take n)).isNone = false := by cases h0 : (peerSyn (p.take n)).isNone <;> simp_all
                    simp only [hps_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpred
                    have hsy : synced a (p.take n) = true := by
                      have hps_s : (peerSyn (p.take n)).isSome = true := by
                        cases h0 : peerSyn (p.take n) <;> simp [h0] at hps_f ⊢
                      unfold synced phase
                      by_cases h1 : established a (p.take n) = true <;>
                        by_cases h2 : (ourFinSeq (p.take n)).isSome = true <;>
                        simp [h1, h2, hps_s]
                    have hrnxt := (hrecv.2.2.2.2.2.2.2.2.2.2 hsy).2.1
                    unfold RcvNxtOk at hrnxt
                    cases hst0 : st with
                    | none =>
                      exfalso
                      have hsome : ∀ (m : Nat), m ≤ n → (peerSyn (p.take m)).isSome = true →
                          (receiveState a (p.take m)).isSome = true := by
                        intro m
                        induction m with
                        | zero => intro _ h; simp [peerSyn, rxs] at h
                        | succ m ihm =>
                          intro hm hps_m
                          have hltm : m < p.length := by omega
                          obtain ⟨em, hem⟩ : ∃ em, p[m]? = some em := ⟨p[m]'hltm, List.getElem?_eq_getElem hltm⟩
                          have htkm : p.take (m + 1) = p.take m ++ [em] := by
                            rw [List.take_add_one, hem, Option.toList_some]
                          rw [htkm]; unfold receiveState
                          rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
                          by_cases hprev : (peerSyn (p.take m)).isSome = true
                          · obtain ⟨rs0, hrs0⟩ := Option.isSome_iff_exists.mp (ihm (by omega) hprev)
                            have h1 : (withPrefix (p.take m)).foldl (receiveStep a) none = some rs0 := hrs0
                            rw [h1]
                            cases em with
                            | received rm =>
                              unfold receiveStep receiveArrival
                              by_cases htk0 : rm.taken = true
                              · by_cases hfd : rs0.finDone = true <;> simp [htk0, hfd]
                              · simp [htk0]
                            | sent _ => simp [receiveStep]
                            | _ => simp [receiveStep]
                          · have hprev_none : peerSyn (p.take m) = none := by
                              cases h0 : peerSyn (p.take m) with
                              | none => rfl
                              | some _ => exact absurd (by simp [h0]) hprev
                            rw [htkm] at hps_m
                            cases em with
                            | received rm =>
                              have hrm_syn_proc : rm.seg.isSyn = true ∧ rm.d.action = .process := by
                                unfold peerSyn at hps_m
                                rw [show rxs (p.take m ++ [.received rm]) = rxs (p.take m) ++ [rm] by
                                  simp [rxs, List.filterMap_append, Event.rx?]] at hps_m
                                rw [List.find?_append] at hps_m
                                have h0 : (rxs (p.take m)).find? (fun r => r.seg.isSyn && r.d.action == .process) = none := hprev_none
                                rw [h0] at hps_m
                                simp only [Option.none_or, List.find?_cons] at hps_m
                                cases hcond0 : (rm.seg.isSyn && rm.d.action == .process)
                                · simp [hcond0] at hps_m
                                · simp only [Bool.and_eq_true, beq_iff_eq] at hcond0; exact hcond0
                              have hevM := hEvs (p.take m, .received rm) (withPrefix_take_snoc p m (.received rm) hem)
                              have hrm_tk : rm.taken = true := by
                                unfold Rx.taken
                                have hverd : rm.d.verdict = .accept := by
                                  have hv0 := hevM.2.2.2.2.2.2.2.2.2.1
                                  rcases hv0 with hv1 | ⟨_, hmiss⟩
                                  · rw [hv1]; unfold rxEffect
                                    simp [hprev_none, hrm_syn_proc.1, hrm_syn_proc.2]
                                  · unfold missingTs tsOkNow handshakeSeen at hmiss
                                    simp [hprev_none] at hmiss
                                simp [hverd, hrm_syn_proc.2]
                              set st0 := (withPrefix (p.take m)).foldl (receiveStep a) none
                              dsimp only [receiveStep]
                              unfold receiveArrival
                              rw [hrm_tk]
                              by_cases hfd0 : (st0.getD
                                { next := rm.seg.header.seq + 1, queued := [], fin := none, finDone := false }).finDone = true
                              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfd0]; rfl
                              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfd0]; rfl
                            | sent tx =>
                              exfalso
                              have hps_eq : peerSyn (p.take m ++ [.sent tx]) = peerSyn (p.take m) := by
                                unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
                              rw [hps_eq, hprev_none] at hps_m; cases hps_m
                            | cwndReduced t =>
                              exfalso
                              have hps_eq : peerSyn (p.take m ++ [.cwndReduced t]) = peerSyn (p.take m) := by
                                unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
                              rw [hps_eq, hprev_none] at hps_m; cases hps_m
                            | pathMtuReduced t k =>
                              exfalso
                              have hps_eq : peerSyn (p.take m ++ [.pathMtuReduced t k]) = peerSyn (p.take m) := by
                                unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
                              rw [hps_eq, hprev_none] at hps_m; cases hps_m
                            | pathMtuConfirmed t k =>
                              exfalso
                              have hps_eq : peerSyn (p.take m ++ [.pathMtuConfirmed t k]) = peerSyn (p.take m) := by
                                unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
                              rw [hps_eq, hprev_none] at hps_m; cases hps_m
                            | pathProbeRequested t sq k =>
                              exfalso
                              have hps_eq : peerSyn (p.take m ++ [.pathProbeRequested t sq k]) = peerSyn (p.take m) := by
                                unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
                              rw [hps_eq, hprev_none] at hps_m; cases hps_m
                            | closed t c =>
                              exfalso
                              have hps_eq : peerSyn (p.take m ++ [.closed t c]) = peerSyn (p.take m) := by
                                unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
                              rw [hps_eq, hprev_none] at hps_m; cases hps_m
                            | closeRequested t =>
                              exfalso
                              have hps_eq : peerSyn (p.take m ++ [.closeRequested t]) = peerSyn (p.take m) := by
                                unfold peerSyn; simp [rxs, List.filterMap_append, Event.rx?]
                              rw [hps_eq, hprev_none] at hps_m; cases hps_m
                      have hps_s : (peerSyn (p.take n)).isSome = true := by
                        cases h0 : peerSyn (p.take n) <;> simp [h0] at hps_f ⊢
                      have := hsome n (le_refl _) hps_s
                      rw [show receiveState a (p.take n) = st from rfl, hst0] at this; cases this
                    | some rs0 =>
                      have hrs_eq : receiveState a (p.take n) = some rs0 := hst0
                      rw [hrs_eq] at hrnxt
                      have hold_eq : old.next = rs0.next := by simp [old, hst0]
                      rw [hold_eq, ← hrnxt]; exact hpred.1
                cases hof : old.fin with
                | none =>
                  rw [hof] at hf; obtain rfl := Option.some.inj hf.symm; exact hnew_le
                | some f0 =>
                  rw [hof] at hf; obtain rfl := Option.some.inj hf.symm
                  split
                  · exact hnew_le
                  · exact hold_inv.2 hdone_f f0 hof
              · exact hold_inv.2 hdone_f f hf
            change (Option.any (fun f => lt32 f nxt) fin = true →
                Option.filter (fun f => Option.any (fun f => lt32 f nxt) fin || r.d.queued.contains f) fin =
                  some (nxt - 1)) ∧
              (Option.any (fun f => lt32 f nxt) fin = false →
                ∀ f, Option.filter (fun f => Option.any (fun f => lt32 f nxt) fin || r.d.queued.contains f) fin = some f →
                  le32 nxt f = true)
            cases hfin_v : fin with
            | none =>
              simp only [Option.any_none, Bool.false_eq_true, Option.filter_none]
              exact ⟨False.elim, fun _ _ hf => by cases hf⟩
            | some f =>
              have hle_f : le32 old.next f = true := hfin_le f hfin_v
              have hqs_le : ∀ y ∈ qs, le32 y f = true := by
                intro y hy
                have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hy).2).2
                simpa [hfin_v] using h2
              have hstep_inv : (lt32 f nxt = true → f = nxt - 1) ∧ (lt32 f nxt = false → le32 nxt f = true) := by
                dsimp only [nxt]
                split
                · exact consumePositions_fin_inv qs f hqs_le qs.length old.next hle_f
                · exact ⟨fun hlt => absurd hlt (by rw [le32_not_lt32 hle_f]; decide), fun _ => hle_f⟩
              simp only [Option.any_some]
              refine ⟨fun hlt => ?_, fun hlt f' hf' => ?_⟩
              · rw [hlt]; simp [hstep_inv.1 hlt]
              · have hmem_f : f' = f := by
                  simp only [Option.filter, hlt, Bool.false_or] at hf'
                  split at hf'
                  · exact (Option.some.inj hf').symm
                  · cases hf'
                subst hmem_f
                exact hstep_inv.2 hlt
        · have htk_f : r.taken = false := by cases h0 : r.taken <;> simp_all
          simp only [htk_f, Bool.not_false, ↓reduceIte]
          cases hst0 : st with
          | none => simp [FinInv]
          | some rs0 =>
            rw [hst0] at hih
            simp only [Option.map_some, FinInv]
            refine ⟨fun hdone => ?_, fun hdone f hf => ?_⟩
            · have hfilt : rs0.fin.filter (fun _ => true) = rs0.fin := by cases rs0.fin <;> rfl
              rw [hdone]; simp only [Bool.true_or, hfilt]; exact hih.1 hdone
            · have hf0 : rs0.fin = some f := by
                cases h0 : rs0.fin with
                | none => rw [h0] at hf; cases hf
                | some f0 =>
                  rw [h0] at hf; simp only [Option.filter] at hf
                  split at hf
                  · obtain rfl := Option.some.inj hf; rfl
                  · cases hf
              exact hih.2 hdone f hf0
      | sent _ =>
        cases hst0 : st with
        | none => simp [receiveStep, FinInv]
        | some rs0 => rw [hst0] at hih; simpa [receiveStep, FinInv] using hih
      | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closed _ _ | closeRequested _ =>
        simpa [receiveStep] using hih
  simpa using haux p.length (le_refl _)

theorem peerFinSeq_eq_rcvNxt_sub_one {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) :
    peerFinSeq a p = some (rs.next - 1) := by
  have hinv := receiveState_finInv hvu
  rw [hrs] at hinv
  unfold peerFinSeq
  simp [hrs, hdone, hinv.1 hdone]

/-! ## `ValidTraceUntimed` and `EndpointTraceUntimed` on the ended `TIME-WAIT` incarnation -/

private theorem acksSpent_snoc_received (a : Agreed) (p : List Event) (r : Rx) :
    acksSpent a (p ++ [.received r]) = acksSpent a p := by
  unfold acksSpent
  rw [withPrefix_snoc, List.filter_append]
  simp

private theorem txs_snoc_received (p : List Event) (r : Rx) :
    txs (p ++ [.received r]) = txs p := by
  unfold txs; rw [List.filterMap_append]; simp [Event.tx?]

private theorem ourSyns_snoc_received (p : List Event) (r : Rx) :
    ourSyns (p ++ [.received r]) = ourSyns p := by
  unfold ourSyns; rw [txs_snoc_received]

private theorem bytesSent_snoc_received (p : List Event) (r : Rx) (t : Nat) :
    bytesSent (p ++ [.received r]) t = bytesSent p t := by
  unfold bytesSent; rw [txs_snoc_received]

private theorem peerSyn_snoc_reopen (p : List Event) (r : Rx) (hreop : r.d.action = .reopen) :
    peerSyn (p ++ [.received r]) = peerSyn p := by
  unfold peerSyn
  rw [show rxs (p ++ [.received r]) = rxs p ++ [r] by simp [rxs, List.filterMap_append, Event.rx?]]
  rw [List.find?_append]
  cases h : (rxs p).find? (fun x => x.seg.isSyn && x.d.action == .process) with
  | some _ => rfl
  | none => simp [hreop]

private theorem peerSyns_snoc_reopen (p : List Event) (r : Rx) (hreop : r.d.action = .reopen) :
    peerSyns (p ++ [.received r]) = peerSyns p := by
  unfold peerSyns
  have hrxs : rxs (p ++ [.received r]) = rxs p ++ [r] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hsyn : (rxs (p ++ [.received r])).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) =
      (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) := by
    rw [hrxs, List.find?_append]
    cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
    | some _ => rfl
    | none => simp [hreop]
  have hcsa : crossingSynAck p r = false := by
    unfold crossingSynAck
    cases (txs p).find? (·.seg.isInitialSyn) <;> cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;>
      simp [hreop]
  have hsynAck : (withPrefix (p ++ [.received r])).findSome? (fun pe =>
      match pe.2 with
      | .received r =>
        if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) =
      (withPrefix p).findSome? (fun pe =>
      match pe.2 with
      | .received r =>
        if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) := by
    rw [withPrefix_snoc, List.findSome?_append]
    cases (withPrefix p).findSome? _ with
    | some _ => rfl
    | none => simp [hreop, hcsa]
  dsimp only
  rw [hsyn]
  have hlist :
      [(rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) |>.map (·.seg),
       (withPrefix (p ++ [.received r])).findSome? (fun pe =>
        match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
        | _ => none)] =
      [(rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) |>.map (·.seg),
       (withPrefix p).findSome? (fun pe =>
        match pe.2 with
        | .received r =>
          if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
        | _ => none)] := by rw [hsynAck]
  exact congrArg (List.filterMap id) hlist

private theorem agreedOk_snoc_reopen (v : IpVersion) (rShift : Nat) (p : List Event) (x : Rx)
    (a : Agreed) (hreop : x.d.action = .reopen) (hAg : AgreedOk v rShift p a) :
    AgreedOk v rShift (p ++ [.received x]) a := by
  have hps := peerSyn_snoc_reopen p x hreop
  have hpss := peerSyns_snoc_reopen p x hreop
  have hos := ourSyns_snoc_received p x
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hcs : crossingSyns (p ++ [.received x]) = crossingSyns p := by
    unfold crossingSyns
    rw [hos, hrxs, List.any_append, List.any_cons, List.any_nil]
    have hreop_ne : (RxAction.reopen == RxAction.process) = false := rfl
    simp [hreop, hreop_ne]
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  have hcas : crossingAckSeen (p ++ [.received x]) = crossingAckSeen p := by
    unfold crossingAckSeen
    rw [txs_snoc_received, hrxs]
    cases (txs p).find? (·.seg.isInitialSyn) with
    | none => rfl
    | some _ => dsimp only; rw [List.any_append, List.any_cons, List.any_nil]; simp [hreop]
  have hco : crossingOptionsSettled (p ++ [.received x]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hpss, hos]
  unfold AgreedOk at hAg ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hco]
  exact hAg

theorem sndState_snoc_reopen (a : Agreed) (p : List Event) (x : Rx) (hreop : x.d.action = .reopen) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold sndStep
  simp [hreop]

theorem validTraceUntimed_snoc_reopen {Secret : Type}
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
    (hreop : x.d.action = .reopen)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro cap hc; rw [sndState_snoc_reopen a p x hreop]; exact hCap cap hc
  · exact timesOk_snoc p (.received x) hTimes ht
  · intro hany
    rw [txs_snoc_received] at hany
    have h1 := hTsClk hany
    have hfn : bytesSent (p ++ [.received x]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_received p x t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_received] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [TcpLayerTopDataRfc.take_snoc_of_le hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.received x]).take n = p ++ [Event.received x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_received]
        have hrxs : (rxs (p ++ [.received x])).length = (rxs p).length + 1 := by
          simp [rxs, List.filterMap_append, Event.rx?]
        rw [hrxs]
        have h0 := hAckCnt.1 p.length
        rw [List.take_length] at h0; omega
    · intro pe hpe
      rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨agreedOk_snoc_reopen _ _ p x a hreop hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h _ => absurd h (by simp [hnla]),
        fun _ hge => by simp [Event.time] at hge; omega,
        hrecv⟩

private theorem not_outstanding_lt32_self {st : SndState} {y : UInt32}
    (hst_le : le32 st.una st.nxt = true)
    (ho : outstanding st y = true) (hlt : lt32 y st.una = true) : False := by
  unfold outstanding at ho
  have hir : inRange32 st.una (st.nxt - st.una).toNat y = true := (Bool.and_eq_true _ _ |>.mp ho).2
  rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hir
  unfold TcpProtoSpec.Before.inRange32 at hir
  rw [decide_eq_true_eq] at hir
  have hnxt_lt := (le32_iff_sub_lt st.una st.nxt).mp hst_le
  have hle : le32 st.una y = true := (le32_iff_sub_lt st.una y).mpr (by omega)
  have := le32_not_lt32 hle
  rw [hlt] at this; cases this

private theorem take_snoc_le {α : Type} (l : List α) (e : α) {k : Nat} (hk : k ≤ l.length) :
    (l ++ [e]).take k = l.take k :=
  List.take_append_of_le_length hk

private theorem reactionEnd_snoc_local {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnr : e.isReaction = false) {i : Nat} (hi : i < tr.length) :
    reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
  TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr e i hi hnr

private theorem proj_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    proj (tr ++ [Entry.received x m]) = proj tr ++ [.received x] := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

private theorem acksNew_reopen (a : Agreed) (p : List Event) (x : Rx) (hreop : x.d.action = .reopen) :
    acksNew a p x = false := by
  unfold acksNew
  rw [sndState_snoc_reopen a p x hreop]
  exact le32_not_lt32 (by unfold le32; simp)

private theorem repairs_reopen {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (hreop : x.d.action = .reopen) : repairs a tr x = false := by
  unfold repairs
  cases (lossEpisode a tr).1 <;> simp [acksNew_reopen a (proj tr) x hreop]

private theorem getElem?_snoc_lt_local {α : Type} {l : List α} {x : α} {k : Nat} (hk : k < l.length) :
    (l ++ [x])[k]? = l[k]? := List.getElem?_append_left hk

private theorem lt_of_getElem?_snoc_ne_local {α : Type} {l : List α} {x y : α} {k : Nat}
    (hk : (l ++ [x])[k]? = some y) (hne : y ≠ x) : k < l.length := by
  have hlt : k < (l ++ [x]).length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [List.length_append, List.length_singleton] at hlt
  by_contra hge
  have hkeq : k = l.length := by omega
  subst hkeq; simp at hk; exact hne hk.symm

private theorem inResponse_snoc_le_local {M : Type} (tr : List (Entry M)) (e : Entry M)
    {j i : Nat} (hi : i < tr.length) :
    inResponse (tr ++ [e]) j i = inResponse tr j i :=
  TcpLayerTopDataRfc.inResponse_snoc_of_le tr e j i (by omega)

private theorem maxSmssInRange_snoc_lt_local {M : Type} (tr : List (Entry M)) (e : Entry M)
    {i hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e]) i hi = maxSmssInRange tr i hi :=
  TcpLayerTopDataRfc.maxSmssInRange_snoc_of_lt tr e i hi hhi

private theorem rtoAtReaction_snoc_nonReaction_local {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (hnr : e.isReaction = false) {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [e]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr e i hi hnr]
  have hle : reactionEnd tr i ≤ tr.length := TcpLayerTopDataRfc.reactionEnd_le_length tr i hi
  rw [TcpLayerTopDataRfc.take_snoc_of_le hle]

private theorem range_filter_snoc_local {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]; simp [hlast]

private theorem forall_prefixes_snoc_local {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [TcpLayerUser.prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

private theorem lt_of_inResponse_local {M : Type} {tr : List (Entry M)} {j i : Nat}
    (h : inResponse tr j i = true) : j < i := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- Complete endpoint-trace and finished-obligation proof for the ended `TIME-WAIT`
incarnation `tr ++ [.received x m]` on RFC 6191 §2 reopen. -/
theorem endpoint_snoc_reopen_old {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (x : Rx) (m : RecvMore)
    (het : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hports : ∀ y ∈ (proj tr).filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hne : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hnpab : pendingAbort a (proj tr) = false)
    (hnla : lastAck a (proj tr) = false)
    (htw_lt : x.t < twAnchor a (proj tr) + 2 * mslMs)
    (hreop : x.d.action = .reopen)
    (hrecv : RecvOk net (cfgOf secret) a (proj tr) x)
    (hsnd_le : le32 (sndState a (proj tr)).una (sndState a (proj tr)).nxt = true)
    (hnabort : tr.any Entry.abortCall = false)
    (hm_loc : m.localAddress = net.localAddress)
    (hm_rr : x.arrival.returnRoute = none) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened ∧
    owedReplies a (proj (tr ++ [.received x m])) = [] ∧
    pendingAbort a (proj (tr ++ [.received x m])) = false ∧
    ended (proj (tr ++ [.received x m])) = true ∧
    RetransmittedOnExpiry a (tr ++ [.received x m]) ∧
    ActiveOpenSentOk net a (tr ++ [.received x m]) := by
  let e : Entry M := .received x m
  let tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have hproj_eq : proj tr' = proj tr ++ [.received x] := proj_snoc_received tr x m
  have hend' : ended (proj tr') = true := by
    rw [hproj_eq]; unfold ended
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [hreop]
  have howed' : owedReplies a (proj tr') = [] := by
    rw [hproj_eq]; unfold owedReplies
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold owedStep; simp [hreop]
  have hpab' : pendingAbort a (proj tr') = false := by
    rw [hproj_eq]; unfold pendingAbort
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hne_sent : ∀ s n, e ≠ Entry.sent s n := fun _ _ h => by dsimp [e] at h; cases h
  have hne_rtt : ∀ t r, e ≠ Entry.rtt t r := fun _ _ h => by dsimp [e] at h; cases h
  have hne_tim : ∀ t, e ≠ Entry.timerExpired t := fun _ h => by dsimp [e] at h; cases h
  have hne_cwnd : ∀ t, e ≠ Entry.wire (.cwndReduced t) := fun _ h => by dsimp [e] at h; cases h
  have hne_cl : ∀ t c, e ≠ Entry.wire (.closed t c) := fun _ _ h => by dsimp [e] at h; cases h
  have hne_rep : ∀ t r, e ≠ Entry.report t r := fun _ _ h => by dsimp [e] at h; cases h
  have hne_icmp : ∀ t ie, e ≠ Entry.icmp t ie := fun _ _ h => by dsimp [e] at h; cases h
  have hne_loss : ∀ t y, e ≠ Entry.lossDetected t y := fun _ _ h => by dsimp [e] at h; cases h
  have hne_cong : ∀ t c, e ≠ Entry.congestion t c := fun _ _ h => by dsimp [e] at h; cases h
  have hne_user : ∀ t c, e ≠ Entry.user t c := fun _ _ h => by dsimp [e] at h; cases h
  have hne_ref : ∀ t c er, e ≠ Entry.refused t c er := fun _ _ _ h => by dsimp [e] at h; cases h
  have hno_closed_in_tr : ∀ (i : Nat) t c, tr[i]? = some (Entry.wire (.closed t c)) → False := by
    intro i t c hi
    have hmem : Entry.wire (.closed t c) ∈ tr := List.mem_of_getElem? hi
    have hmem_p : Event.closed t c ∈ proj tr := List.mem_filterMap.mpr ⟨_, hmem, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem_p
    have hwp := withPrefix_take_snoc (proj tr) k (.closed t c) hk
    have hend_t : ended (proj tr) = true := by
      unfold ended; exact List.any_eq_true.mpr ⟨_, hwp, rfl⟩
    rw [hne] at hend_t; cases hend_t
  have ht_ev : ∀ ev ∈ proj tr, ev.time ≤ x.t := by
    intro ev hev
    obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp hev
    have hteq : ev.time = en.time := by
      cases en with
      | sent _ _ => simp [Entry.event?] at hpr; subst hpr; rfl
      | received _ _ => simp [Entry.event?] at hpr; subst hpr; rfl
      | wire w => simp [Entry.event?] at hpr; subst hpr; rfl
      | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; rfl
      | _ => simp [Entry.event?] at hpr
    rw [hteq]; exact ht en hen
  rcases het with
    ⟨hShape, hTimes, hCfgV, hTsEq, hValid,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr') := by
    rw [hproj_eq]
    exact validTraceUntimed_snoc_reopen cfgOf secret net tolPpm a (proj tr) x hValid
      hports ht_ev hne hnrst hnpab hnla htw_lt hreop hrecv
  have hnot_out_end : ∀ (s : Tx) (n : SendMore) x' m' (i : Nat),
      tr'[tr.length]? = some (.received x' m') →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState a (proj (tr'.take tr.length))) y = true ∧
        lt32 y (sndState a (proj (tr'.take (tr.length + 1)))).una = true) → False := by
    intro s n x' m' _ hget ⟨y, _, hout, hlt⟩
    have hxeq : x' = x := by
      have : some e = some (.received x' m') := by simpa [tr'] using hget
      exact (Entry.received.inj (Option.some.inj this)).1.symm
    have htk1 : tr'.take tr.length = tr := by simp [tr']
    have htk2 : tr'.take (tr.length + 1) = tr' := List.take_of_length_le (by simp [tr'])
    rw [htk1] at hout
    rw [htk2, hproj_eq, sndState_snoc_reopen a (proj tr) x hreop] at hlt
    exact not_outstanding_lt32_self hsnd_le hout hlt
  have hnot_last_recv_eq : ∀ j x' m', tr'[j]? = some (.received x' m') →
      j = tr.length → x' = x ∧ m' = m := by
    intro j x' m' hj hjeq
    subst hjeq
    have : some e = some (.received x' m') := by simpa [tr'] using hj
    have h1 := Entry.received.inj (Option.some.inj this)
    exact ⟨h1.1.symm, h1.2.symm⟩
  refine ⟨?_, ?_, howed', hpab', hend',
    fun _ _ _ _ _ => Or.inr (Or.inr hend'),
    fun _ _ _ _ _ _ _ => Or.inr hend'⟩
  · -- EndpointTraceUntimed
    refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro u hu
      rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with h | rfl
      · exact hShape u h
      · trivial
    -- EntryTimesOk
    · intro i j hij u v hu hv
      have hjlt : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hv).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        have hv' : v = e := Option.some.inj (by simpa [tr'] using hv.symm)
        subst hv'
        rw [getElem?_snoc_lt_local (by omega)] at hu
        exact ht u (List.mem_of_getElem? hu)
      · rw [getElem?_snoc_lt_local (by omega)] at hu hv
        exact hTimes i j hij u v hu hv
    -- RttClearOk, RetransmitTimingOk
    · exact forall_prefixes_snoc_local hRttClear trivial
    · exact forall_prefixes_snoc_local hRetxTim trivial
    -- TimeoutResendOk
    · intro i j t0 hij hi hne0
      dsimp only
      intro s ms hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s ms).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hne0 hsack
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hlt
      rw [take_snoc_le tr e (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_snoc_lt_local (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne0 s ms hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt_local (by omega)],
        by rwa [take_snoc_le tr e (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne_local hk (hne_rtt tk r).symm
      rw [getElem?_snoc_lt_local hklt] at hk
      obtain ⟨j, xr, mr, hjk, htrig, hnrtt, hacks, hsrc⟩ := hRttSamp k tk r hk
      refine ⟨j, xr, mr, hjk, by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], ?_⟩
      rcases hsrc with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ |
        ⟨hts_on, ts_i, ts_s, ts_n, hts_lt, hts_at, hts_r, hts_ts⟩
      · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt_local (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr,
          by rwa [take_snoc_le tr e (by omega)]⟩
      · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], ts_i, ts_s, ts_n, hts_lt,
          by rwa [getElem?_snoc_lt_local (by omega)], hts_r, hts_ts⟩
    -- RttPerRttOk
    · intro i j s n xr mr hij _ hi hj hss honce hout _
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hout)
      · have hjlt : j < tr.length := by omega
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss honce
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n xr mr hij hi hj hss honce hout
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, hik, by rwa [reactionEnd_snoc_local tr e hnr hjlt],
          tk, r, by rwa [getElem?_snoc_lt_local hklt]⟩
    -- R1Ok
    · intro i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent z n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss1
      rw [take_snoc_le tr e (by omega)] at hss2 hreach hpa
      have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
          streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
        fun k hik hkj w o hk hsw =>
          hmid k hik hkj w o (by rwa [getElem?_snoc_lt_local (by omega)])
            (by rwa [take_snoc_le tr e (by omega)])
      obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
      refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt_local (by omega)]⟩, fun hron => ?_⟩
      rw [take_snoc_le tr e (by omega)] at hron
      obtain ⟨k2, t2, h2a, h2b, hk2⟩ := hrep hron
      have hk2lt : k2 < tr.length := by have := h2a.1; omega
      refine ⟨k2, t2, ?_, ?_, by rwa [getElem?_snoc_lt_local hk2lt]⟩
      · obtain ⟨ha, hb, hc⟩ := h2a
        refine ⟨ha, fun l hl1 hl2 => ?_, fun l rl ml hl1 hl2 hget => ?_⟩
        · rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]
          exact hb l hl1 hl2
        · rw [getElem?_snoc_lt_local (by omega)] at hget
          rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]
          exact hc l rl ml hl1 hl2 hget
      · rwa [take_snoc_le tr e (by omega)]
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent z n).symm
        rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_local tr e (by omega)],
            Or.inl (by rwa [getElem?_snoc_lt_local hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_local tr e (by omega)],
            Or.inr ⟨by rwa [take_snoc_le tr e (by omega)],
              by rwa [take_snoc_le tr e (by omega)],
              by rwa [getElem?_snoc_lt_local hklt]⟩⟩
    -- TimeoutCloseOk
    · intro i ti c' hc' hi
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti c').symm
      rw [getElem?_snoc_lt_local hilt] at hi
      exact False.elim (hno_closed_in_tr i ti c' hi)
    -- KeepAliveOk
    · exact forall_prefixes_snoc_local hKeepAlive trivial
    -- CongestionRecordsOk
    · refine ⟨forall_prefixes_snoc_local hCongRec.1 trivial,
        fun i ti hi hest hcs heo j s ms hij hj hss hdata => ?_,
        fun i xr mr hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s ms).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hcs heo
        rw [take_snoc_le tr e (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo j s ms hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt_local (by omega)], hcwnd,
          fun hnr0 => by rw [take_snoc_le tr e (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hacks hrec hlep hpc
        rw [take_snoc_le tr e (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2 i xr mr hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt_local (by omega)], hle⟩
    -- CaPerRttOk
    · intro i j s n xr mr hij hi hj hss hout
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hout)
      · have hjlt : j < tr.length := by omega
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        have hre_eq := reactionEnd_snoc_local tr e hnr hjlt
        have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := TcpLayerTopDataRfc.reactionEnd_gt tr j
          omega
        dsimp only
        rw [hre_eq, maxSmssInRange_snoc_lt_local tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_local (by simp; omega)]
        refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n xr mr hij hi hj hss hout)
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt_local hklt, take_snoc_le tr e (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_snoc_local hCwndBnd trivial
    -- EceTimerOk
    · refine ⟨fun i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        rw [take_snoc_le tr e (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i xr mr hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_local (by omega)],
          by rwa [rtoAtReaction_snoc_nonReaction_local cfg.rto a tr e hnr hilt]⟩
      · have hklt := lt_of_getElem?_snoc_ne_local hk (hne_tim tk).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with | .timerExpired _ => False | _ => True) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt_local (by omega)])
        rw [rtoAtReaction_snoc_nonReaction_local cfg.rto a tr e hnr hilt]
        exact hEceTim.2 i xr mr hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s n).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hmay hcv hred
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i xr mr pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt_local (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j s ms hij hj hnsyn hnd hnp => ?_,
        fun i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s ms).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hcv hrec hect
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_local (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s ms).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hect
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j s ms hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_local (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s n).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hmay hect hcv hred
        rw [take_snoc_le tr e (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i xr mr pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt_local (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cwnd ti).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt_local (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨xr, mr, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt_local (by omega)],
            by rwa [take_snoc_le tr e (by omega)], hlt, by rwa [take_snoc_le tr e (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt_local (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt_local (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨xr, mr, by rwa [getElem?_snoc_lt_local (by omega)], h1, h2,
            by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))
    -- CloseReportOk
    · intro i hi_lt
      refine ⟨fun xr mr hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt : i < tr.length := by simp [tr'] at hi_lt; omega
        rw [getElem?_snoc_lt_local hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i xr mr hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 xr mr hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le_local tr e (by omega)], by rw [getElem?_snoc_lt_local hklt, take_snoc_le tr e (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti cl).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        exact False.elim (hno_closed_in_tr i ti cl hi)
    -- UrgentReportOk
    · intro i xr mr hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hreop] at hact; cases hact
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
        obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i xr mr hi hact hest hfin uOff huo hcu hup
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
          by rwa [getElem?_snoc_lt_local hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_snoc_local hSendUrg trivial
    -- WindowUpdateBackedOk
    · intro i s ms hi
      dsimp only
      intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_sent s ms).symm
      have hjlt : j < tr.length := by omega
      rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢
      rw [take_snoc_le tr e (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt_local (by omega)])
      exact hWinUpd i s ms hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    -- UserCallsStateOk
    · exact forall_prefixes_snoc_local hUserState trivial
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j s ms hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_user ti ci).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j s ms hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun s ms hmem => ?_, fun xr mr hmem => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h | h
            · exact hs s ms h
            · exact absurd h.symm (hne_sent s ms)
          · rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h | h
            · exact hr xr mr h
            · obtain ⟨rfl, rfl⟩ := Entry.received.inj h
              rw [← hla]; exact hm_loc
        · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s ms).symm
          rw [getElem?_snoc_lt_local hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt_local (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j s ms hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt_local (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt_local hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s ms).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j s ms hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt_local (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_snoc_local (hPush hnf) trivial
    -- IcmpOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_rep ti _).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_icmp ti ie).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le tr e (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt_local hi1]⟩
        · refine ⟨fun s ms hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_snoc_ne_local hk (hne_sent s ms).symm
            have hi1 : i + 1 < tr.length := by omega
            rw [getElem?_snoc_lt_local hklt] at hk
            rw [take_snoc_le tr e (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [getElem?_snoc_lt_local (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 s ms hk hrst
          · have hklt := lt_of_getElem?_snoc_ne_local hk (hne_cl tk .abort).symm
            rw [getElem?_snoc_lt_local hklt] at hk
            exact False.elim (hno_closed_in_tr k tk .abort hk)
    -- IpFieldsOk
    · exact forall_prefixes_snoc_local hIpFields trivial
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, fun i j s n xr mr ep hij hi hj hss hep hout => ?_,
        fun i xr mr hi hrep _ => ?_, fun i xr mr hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, fun i s n ep r hi hss hep hr => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
          by rwa [getElem?_snoc_lt_local hklt], hle⟩
      · have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hout)
        · have hjlt : j < tr.length := by omega
          have hilt : i < tr.length := by omega
          rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hss hep
          rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
          simp only [tr', List.length_append, List.length_singleton]
          rw [range_filter_snoc_local (by simp [e])]
          refine le_trans (le_of_eq (congrArg List.length ?_))
            (hLossRec.2.1 i j s n xr mr ep hij hi hj hss hep hout)
          apply List.filter_congr
          intro k hk
          have hklt : k < tr.length := List.mem_range.mp hk
          rw [getElem?_snoc_lt_local hklt, take_snoc_le tr e (by omega)]
      · have hi_le : i < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        by_cases hieq : i = tr.length
        · obtain ⟨hxr, -⟩ := hnot_last_recv_eq i xr mr hi hieq
          rw [hxr, repairs_reopen a _ x hreop] at hrep; cases hrep
        · have hilt : i < tr.length := by omega
          rw [getElem?_snoc_lt_local hilt] at hi
          rw [take_snoc_le tr e (by omega)] at hrep
          obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i xr mr hi hrep
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
            by rwa [getElem?_snoc_lt_local hklt], hle⟩
      · have hklt := lt_of_getElem?_snoc_ne_local hk (hne_cong tk cv).symm
        have hi_le : i < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
        by_cases hieq : i = tr.length
        · obtain ⟨hxr, -⟩ := hnot_last_recv_eq i xr mr hi hieq
          rw [hxr, repairs_reopen a _ x hreop] at hrep; cases hrep
        · have hilt : i < tr.length := by omega
          rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hklt] at hk
          rw [take_snoc_le tr e (by omega)] at hrep
          rw [take_snoc_le tr e (by omega)] at hcub hpc
          rw [reactionEnd_snoc_local tr e hnr hilt] at hrek
          have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ => False
               | .congestion _ c' =>
                   reactionEnd tr i ≤ j →
                   ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro j hij hjk e' hj
            have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt_local (by omega)])
            cases e' with
            | congestion _ c' =>
              intro hre pc' hpc'
              exact hm (by rw [reactionEnd_snoc_local tr e hnr hilt]; exact hre) pc'
                (by rwa [take_snoc_le tr e (by omega)])
            | _ => exact hm
          exact hLossRec.2.2.2.1 i xr mr hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq; exact False.elim (hnot_out_end s n x' m' i' hj hout)
        · have hjlt : j < tr.length := by omega
          have hi'lt : i' < tr.length := by omega
          have hilt : i < tr.length := by omega
          rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hi'lt] at hi'
          rw [getElem?_snoc_lt_local hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hrep
          rw [take_snoc_le tr e (by omega)] at hss
          rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
          have hre_eq := reactionEnd_snoc_local tr e hnr hjlt
          have hre_le := TcpLayerTopDataRfc.reactionEnd_le_length tr j hjlt
          have hhi_lt : reactionEnd tr j - 1 < tr.length := by
            have : j + 1 ≤ reactionEnd tr j := TcpLayerTopDataRfc.reactionEnd_gt tr j
            omega
          rw [hre_eq] at hmid ⊢
          rw [maxSmssInRange_snoc_lt_local tr e hhi_lt]
          simp only [tr', List.length_append, List.length_singleton]
          rw [range_filter_snoc_local (by simp; omega)]
          have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
              (match e' with
               | .lossDetected _ _ | .timerExpired _ => False
               | .congestion _ c' =>
                   reactionEnd tr i ≤ k →
                   ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
               | _ => True) := by
            intro k hik hkh e' hk
            have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt_local (by omega)])
            cases e' with
            | congestion _ c' =>
              intro hre pc' hpc'
              exact hm (by rw [reactionEnd_snoc_local tr e hnr hilt]; exact hre) pc'
                (by rwa [take_snoc_le tr e (by omega)])
            | _ => exact hm
          refine le_trans (le_of_eq (congrArg List.sum ?_))
            (hLossRec.2.2.2.2.1 i j s n xr mr hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
          apply List.map_congr_left
          intro k hk
          have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
          rw [getElem?_snoc_lt_local hklt, take_snoc_le tr e (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
          by rwa [getElem?_snoc_lt_local hklt], hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_sent s n).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hss hep hr
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_local (by simp [e])]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hr)
        apply List.filter_congr; intro k hk
        have hklt : k < tr.length := List.mem_range.mp hk
        rw [getElem?_snoc_lt_local hklt, take_snoc_le tr e (by omega)]
    -- LocalAddressOk
    · intro i j s ms hij hj
      have hjlt := lt_of_getElem?_snoc_ne_local hj (hne_sent s ms).symm
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt_local hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j s ms hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt_local hilt] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt_local hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro xr mr hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h
      · exact hRetRoute xr mr h
      · obtain ⟨rfl, rfl⟩ := Entry.received.inj h
        intro hsome; rw [hm_rr] at hsome; cases hsome
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_snoc_local hSendData trivial
    · exact forall_prefixes_snoc_local hSendAfter trivial
    · exact forall_prefixes_snoc_local hFinAfter trivial
    · exact forall_prefixes_snoc_local hAbortCall (fun h => by rw [hnabort] at h; cases h)
    · exact forall_prefixes_snoc_local hRecvData trivial
    -- AbortCloseOk
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti .abort).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      exact False.elim (hno_closed_in_tr i ti .abort hi)
    -- RefusedOk
    · exact forall_prefixes_snoc_local hRefused trivial
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti .userClose).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        exact False.elim (hno_closed_in_tr i ti .userClose hi)
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_user ti .close).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_local tr e (by omega)], by rwa [getElem?_snoc_lt_local hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_local tr e (by omega)], by rwa [getElem?_snoc_lt_local hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_snoc_local hLossDet trivial
    · exact forall_prefixes_snoc_local hSynReq (fun _ hact => by rw [hreop] at hact; cases hact)
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_local tr e (by omega)], by rwa [getElem?_snoc_lt_local hklt],
            fun j hij hjk s ms => by rw [getElem?_snoc_lt_local (by omega)]; exact hns j hij hjk s ms⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le_local tr e (by omega)], by rwa [getElem?_snoc_lt_local hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti .timeout).symm
        rw [getElem?_snoc_lt_local hilt] at hi
        exact False.elim (hno_closed_in_tr i ti .timeout hi)
    -- ReportSoundOk
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_rep ti r).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse_local hir
        exact ⟨j, tc, cl, by rwa [inResponse_snoc_le_local tr e (by omega)],
          by rwa [getElem?_snoc_lt_local (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, xr, mr, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse_local hir
          exact Or.inl ⟨j, xr, mr, by rwa [inResponse_snoc_le_local tr e (by omega)],
            by rwa [getElem?_snoc_lt_local (by omega)], hact⟩
        · have hji := lt_of_inResponse_local hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_local tr e (by omega)],
            by rwa [getElem?_snoc_lt_local (by omega)]⟩)
        · have hji := lt_of_inResponse_local hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_local tr e (by omega)],
            by rwa [getElem?_snoc_lt_local (by omega)]⟩))
        · have hji := lt_of_inResponse_local hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le_local tr e (by omega)],
            by rwa [getElem?_snoc_lt_local (by omega)]⟩)))
        · have hji := lt_of_inResponse_local hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le_local tr e (by omega)],
            by rwa [getElem?_snoc_lt_local (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse_local hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le_local tr e (by omega)],
          by rwa [getElem?_snoc_lt_local (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse_local hir
        exact ⟨j, tu, by rwa [inResponse_snoc_le_local tr e (by omega)],
          by rwa [getElem?_snoc_lt_local (by omega)],
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, ti', ie, hir, hj, h1, h2, h3, h4, hinf⟩ := hrs
        have hji := lt_of_inResponse_local hir
        exact ⟨j, ti', ie, by rwa [inResponse_snoc_le_local tr e (by omega)],
          by rwa [getElem?_snoc_lt_local (by omega)], h1, h2, h3, h4,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | excessiveRetransmission =>
        obtain ⟨y, ho, hreach, hpa⟩ := hrs
        exact ⟨y, by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      | userTimeout =>
        rcases hrs with ⟨j, tc, hir, hj, hexp⟩ | ⟨j, te, hir, hj, hexp⟩
        · have hji := lt_of_inResponse_local hir
          exact Or.inl ⟨j, tc, by rwa [inResponse_snoc_le_local tr e (by omega)],
            by rwa [getElem?_snoc_lt_local (by omega)],
            by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse_local hir
          exact Or.inr ⟨j, te, by rwa [inResponse_snoc_le_local tr e (by omega)],
            by rwa [getElem?_snoc_lt_local (by omega)],
            by rwa [take_snoc_le tr e (by omega)]⟩
      | urgent n =>
        obtain ⟨j, xr, mr, hji, hre, hj, hact, hest, hfin, uOff, huo, hlt, hup, hn⟩ := hrs
        exact ⟨j, xr, mr, hji, by rwa [reactionEnd_snoc_local tr e hnr (by omega)],
          by rwa [getElem?_snoc_lt_local (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], uOff,
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
  · -- NoPendingEndpointObligations
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i xr mr hi hact
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hreop] at hact; cases hact
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi
        have := hNoReset i xr mr hi hact; simp [tr']; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti cl).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      exact False.elim (hno_closed_in_tr i ti cl hi)
    · intro i xr mr hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨rfl, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hreop] at hact; cases hact
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
        obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i xr mr hi hact hest hfin uOff huo hcu hup
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
          by rwa [getElem?_snoc_lt_local hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; simp [tr']; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_user ti .close).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      exact ⟨by simp [tr']; omega, fun hq => by have := h2 hq; simp [tr']; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp [tr']; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
        by rwa [getElem?_snoc_lt_local hklt], hle⟩
    · intro i xr mr hi hrep
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      by_cases hieq : i = tr.length
      · obtain ⟨hxr, -⟩ := hnot_last_recv_eq i xr mr hi hieq
        rw [hxr, repairs_reopen a _ x hreop] at hrep; cases hrep
      · have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi
        rw [take_snoc_le tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i xr mr hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
          by rwa [getElem?_snoc_lt_local hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_local tr e hnr hilt],
        by rwa [getElem?_snoc_lt_local hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n xr mr hij hi hj hss honce hout
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq; exact False.elim (hnot_out_end s n xr mr i hj hout)
      · have hjlt : j < tr.length := by omega
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt_local hilt] at hi; rw [getElem?_snoc_lt_local hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss honce
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n xr mr hij hi hj hss honce hout
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, hik, by rwa [reactionEnd_snoc_local tr e hnr hjlt],
          tk, r, by rwa [getElem?_snoc_lt_local hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_tim ti).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; simp [tr']; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne_local hi (hne_cl ti .timeout).symm
      rw [getElem?_snoc_lt_local hilt] at hi
      exact False.elim (hno_closed_in_tr i ti .timeout hi)

/-! ## `EndpointTraceUntimed` and `RowMatchesInc` facts on the fresh reopened incarnation -/

/-- Carried application settings form a valid prefix of the reopened log. -/
theorem endpoint_reopen_settings_prefix {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (hcfg : cfg.Valid) (hts : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a [])
    (hsettings : ∀ e ∈ tr, e.setting = true) (htimes : EntryTimesOk tr) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr true ∧
      NoPendingEndpointObligations cfg a tr true := by
  induction tr using List.reverseRecOn with
  | nil =>
    constructor
    · simp [EndpointTraceUntimed, ShapeOk, EntryTimesOk, proj, hcfg, hts, hvalid,
        RttClearOk, RetransmitTimingOk, TimeoutResendOk, RttSamplesOk, RttPerRttOk,
        R1Ok, R2Ok, TimeoutCloseOk, KeepAliveOk, CongestionRecordsOk, CaPerRttOk,
        CwndBoundOk, EceTimerOk, EcnResponseOk, CwndReducedOk, CloseReportOk,
        UrgentReportOk, SendUrgentOk, WindowUpdateBackedOk, UserCallsStateOk, OpenOk,
        PushOk, IcmpOk, IcmpPathMtuOk, IpFieldsOk, LossRecoveryOk, RecoveryRoundOk, LocalAddressOk,
        ReturnRouteFromOptionOk, SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk,
        ReceiveDataOk, AbortCloseOk, RefusedOk, CloseCallOk, LossDetectedOk, SynRequiresOpenOk,
        UserTimeoutOk, ReportSoundOk, TimestampOfferOk, ChallengeThrottleOk, IsnClockDrivenOk,
        prefixes, prefixesAux]
    · simp [NoPendingEndpointObligations, PendingRttSamplesOk]
  | append_singleton tr e ih =>
    have hprev : ∀ x ∈ tr, x.setting = true :=
      fun x h => hsettings x (List.mem_append_left _ h)
    have htimes_prev : EntryTimesOk tr := by
      intro i j hij x y hi hj
      have hjlt := (List.getElem?_eq_some_iff.mp hj).1
      exact htimes i j hij x y
        (by rwa [List.getElem?_append_left (Nat.lt_trans hij hjlt)])
        (by rwa [List.getElem?_append_left hjlt])
    have hwhen : ∀ x ∈ tr, x.time ≤ e.time := by
      intro x hx
      obtain ⟨i, hilt, hi⟩ := List.mem_iff_getElem.mp hx
      exact htimes i tr.length hilt x e
        (by rw [List.getElem?_append_left hilt, List.getElem?_eq_getElem hilt, hi])
        (by simp)
    have hsetting := hsettings e (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨htr, hno⟩ := ih hprev htimes_prev
    cases e with
    | user t c =>
      have hc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting c := by
        cases c <;> simp_all [Entry.setting, UserCall.isSetting,
          TcpLayerTopHandshakeUserTrace.IsStatusOrSetting]
      exact TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_or_setting
        cfgOf secret net tolPpm cfg a tr true t c htr hno hwhen hc (by
          intro h
          subst c
          simp [Entry.setting, UserCall.isSetting] at hsetting)
    | _ => simp [Entry.setting] at hsetting

private theorem settings_prefix_protocol {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (hsettings : ∀ e ∈ tr, e.setting = true) :
    proj tr = [] ∧ lossEpisode a tr = (none, none) ∧ tr.any Entry.abortCall = false := by
  induction tr using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | append_singleton tr e ih =>
    have hprev : ∀ x ∈ tr, x.setting = true :=
      fun x hx => hsettings x (List.mem_append_left _ hx)
    obtain ⟨hproj, hloss, habort⟩ := ih hprev
    have he := hsettings e (List.mem_append_right _ List.mem_cons_self)
    cases e with
    | user t c =>
      constructor
      · rw [HostCalls.Uniq.proj_append, hproj]
        cases c <;> simp [proj, Entry.event?, Entry.setting, UserCall.isSetting] at he ⊢
      · constructor
        · unfold lossEpisode at hloss ⊢
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, hloss]
          rfl
        · cases c <;> simp [List.any_append, Entry.setting, UserCall.isSetting,
            Entry.abortCall, habort] at he ⊢
    | _ => simp [Entry.setting] at he

/-- The accepted SYN extends the log of settings carried into a reopened connection. -/
theorem endpoint_reopen_settings_received {Secret Message : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (y : Rx) (m : RecvMore)
    (hcfg : cfg.Valid) (hts : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (hempty : ValidTraceUntimed cfgOf secret net tolPpm a [])
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a [.received y])
    (hsettings : ∀ e ∈ tr, e.setting = true) (htimes : EntryTimesOk tr)
    (hwhen : ∀ e ∈ tr, e.time ≤ y.t)
    (hprocess : y.d.action = .process) (hestablished : established a [.received y] = false)
    (hlocal : m.localAddress = net.localAddress) (hroute : y.arrival.returnRoute = none)
    (hthrottle : y.d.throttled = false) (hhost : y.d.hostThrottled = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received y m]) true ∧
      NoPendingEndpointObligations cfg a (tr ++ [.received y m]) true := by
  have ⟨htr, hno⟩ := endpoint_reopen_settings_prefix cfgOf secret net tolPpm cfg a tr
    hcfg hts hempty hsettings htimes
  have ⟨hproj, hloss, habort⟩ := settings_prefix_protocol a tr hsettings
  have hkey : ∀ i (e : Entry Message), tr[i]? = some e → e.setting = true :=
    fun _ _ he => hsettings _ (List.mem_of_getElem? he)
  have honly : ∀ i e, (tr ++ [.received y m])[i]? = some e → e.setting = false →
      i = tr.length ∧ e = .received y m := by
    intro i e he hs
    by_cases hi : i < tr.length
    · rw [List.getElem?_append_left hi] at he
      have hh := hkey i e he
      simp [hs] at hh
    · have hle := (List.getElem?_eq_some_iff.mp he).1
      simp only [List.length_append, List.length_singleton] at hle
      have hieq : i = tr.length := by omega
      subst i
      simpa using he.symm
  have htake : (tr ++ [Entry.received y m]).take tr.length = tr := by simp
  have hrepairs : ∀ x, repairs a tr x = false := by simp [repairs, hloss]
  constructor
  · refine TcpLayerTopDataRfcRx.endpointTraceUntimed_snoc_received htr hno ?_ ?_ ?_ hwhen
      ?_ hlocal ?_ habort ?_ ?_ ?_
    · simp [hproj, timeWait, peerFinSeq, receiveState, withPrefix, withPrefixAux]
    · simp [ChallengeArrivalOk, hthrottle, hhost]
    · simp [hproj, ended, withPrefix, withPrefixAux]
    · simpa [hproj] using hvalid
    · simp [hroute]
    · exact fun _ _ => .inr ⟨rfl, List.all_eq_true.mpr hsettings⟩
    · intro i s n _ hi
      have := hkey i (.sent s n) hi
      simp [Entry.setting] at this
    · intro i x n r m' _ hi
      have := hkey i (.received r m') hi
      simp [Entry.setting] at this
  · have hnot : ∀ i (e : Entry Message), (tr ++ [.received y m])[i]? = some e → e.setting = false →
        e ≠ .received y m → False :=
      fun i e he hs hne => hne (honly i e he hs).2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x n hi hreset
      obtain ⟨_, he⟩ := honly i _ hi rfl
      obtain ⟨rfl, rfl⟩ := Entry.received.inj he
      simp [hprocess] at hreset
    · intro i _ _ hi; exact (hnot i _ hi rfl (by intro h; cases h)).elim
    · intro i x n hi _
      obtain ⟨rfl, he⟩ := honly i _ hi rfl
      obtain ⟨rfl, rfl⟩ := Entry.received.inj he
      simp [htake, hproj, hestablished]
    · intro i _ _ hi; exact (hnot i _ hi rfl (by intro h; cases h)).elim
    · intro i t hi; exact (hnot i (.user t .close) hi rfl (by intro h; cases h)).elim
    · intro i _ hi; exact (hnot i _ hi rfl (by intro h; cases h)).elim
    · intro i _ _ hi; exact (hnot i _ hi rfl (by intro h; cases h)).elim
    · intro i x n hi hr
      obtain ⟨rfl, _⟩ := honly i _ hi rfl
      simp [htake, hrepairs] at hr
    · intro i _ _ hi; exact (hnot i _ hi rfl (by intro h; cases h)).elim
    · intro i _ _ _ _ _ _ hi; exact (hnot i _ hi rfl (by intro h; cases h)).elim
    · intro i _ hi; exact (hnot i _ hi rfl (by intro h; cases h)).elim
    · intro i _ hi; exact (hnot i _ hi rfl (by intro h; cases h)).elim

private theorem entries_settingsCarried {M : Type} (l : List (Ev M)) :
    entries (settingsCarried l) = (entries l).filter Entry.setting := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | entry en =>
      cases he : en.setting <;>
        simp [settingsCarried, entries, Ev.setting, he] at ih ⊢
      all_goals rw [ih]
    | _ => simpa [settingsCarried, entries, Ev.setting, Entry.setting] using ih

/-- The actual carried log preserves old setting times and adds the accepted SYN. -/
theorem endpoint_reopen_carried {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (old : List (Ev M)) (y : Rx) (m : RecvMore)
    (hcfg : cfg.Valid) (hts : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (hempty : ValidTraceUntimed cfgOf secret net tolPpm a [])
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a [.received y])
    (htimes : EntryTimesOk (entries old)) (hwhen : ∀ e ∈ entries old, e.time ≤ y.t)
    (hprocess : y.d.action = .process) (hestablished : established a [.received y] = false)
    (hlocal : m.localAddress = net.localAddress) (hroute : y.arrival.returnRoute = none)
    (hthrottle : y.d.throttled = false) (hhost : y.d.hostThrottled = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (entries (reopenCarried old y m)) true ∧
      NoPendingEndpointObligations cfg a (entries (reopenCarried old y m)) true := by
  let l := (entries old).filter Entry.setting
  have horiginal : (entries old).Pairwise (fun x z => x.time ≤ z.time) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    exact htimes i j hij _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  have hsorted : l.Pairwise (fun x z => x.time ≤ z.time) :=
    horiginal.sublist List.filter_sublist
  have htimes' : EntryTimesOk l := by
    intro i j hij x z hi hz
    obtain ⟨hiBound, hiVal⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hzBound, hzVal⟩ := List.getElem?_eq_some_iff.mp hz
    rw [← hiVal, ← hzVal]
    exact List.pairwise_iff_getElem.mp hsorted i j hiBound hzBound hij
  have hmem : ∀ e ∈ l, e ∈ entries old := fun _ he => (List.mem_filter.mp he).1
  have hsetting : ∀ e ∈ l, e.setting = true := fun _ he => (List.mem_filter.mp he).2
  rw [reopenCarried, HostCalls.Uniq.entries_append, entries_settingsCarried]
  exact endpoint_reopen_settings_received cfgOf secret net tolPpm cfg a l y m hcfg hts hempty
    hvalid hsetting htimes' (fun e he => hwhen e (hmem e he)) hprocess hestablished
    hlocal hroute hthrottle hhost

/-- Complete endpoint-trace and protocol facts for the 1-entry fresh reopened
incarnation `[Entry.received y m]` (`reopened = true`). -/
theorem endpoint_singleton_reopen_new {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (aNew : Agreed) (y : Rx) (m : RecvMore)
    (hCfgV : cfg.Valid)
    (hTsEq : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (hMms1 : fixedHeaderLen ≤ (cfgOf secret).mmsR)
    (hMms2 : (cfgOf secret).mmsR ≤ maxSegmentLen net)
    (hCap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → cap ≤ 65535 * 2 ^ maxShift)
    (hPl1 : fixedHeaderLen ≤ (cfgOf secret).initialPathLimit)
    (hPl2 : (cfgOf secret).initialPathLimit ≤ maxSegmentLen net)
    (hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted [.received y] aNew)
    (hrecv : RecvOk net (cfgOf secret) aNew [] y)
    (hy_proc : y.d.action = .process)
    (hy_syn : y.seg.isSyn = true)
    (hy_fin : y.seg.header.flags.fin = false)
    (hy_q : y.d.queued = [])
    (hy_rr : y.arrival.returnRoute = none) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg aNew ([Entry.received y m] : List (Entry M)) true ∧
    NoPendingEndpointObligations cfg aNew ([Entry.received y m] : List (Entry M)) true ∧
    owedReplies aNew [.received y] = [.synAck] ∧
    ended [.received y] = false ∧
    awaitingRstClose [.received y] = false ∧
    pendingAbort aNew [.received y] = false ∧
    phase aNew [.received y] = .synReceived ∧
    established aNew [.received y] = false ∧
    ourSyns [.received y] = [] ∧
    peerSyn [.received y] = some y ∧
    receiveState aNew [.received y] =
      some { next := y.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
  have hproj : proj ([Entry.received y m] : List (Entry M)) = [.received y] := by
    simp [proj, Entry.event?]
  have hps : peerSyn [.received y] = some y := by
    simp [peerSyn, rxs, Event.rx?, hy_syn, hy_proc]
  have hos : ourSyns [.received y] = [] := by
    simp [ourSyns, txs, Event.tx?]
  have hsnd : sndState aNew [.received y] = { iss := none, una := 0, nxt := 0, wnd := none, maxWnd := 0 } := by
    simp [sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  have hest : established aNew [.received y] = false := by
    unfold established; rw [hps, hsnd]; rfl
  have hof : ourFinSeq [.received y] = none := by
    simp [ourFinSeq, txs, Event.tx?]
  have hph : phase aNew [.received y] = .synReceived := by
    unfold phase; simp [hest, hps, hof]
  have hend : ended [.received y] = false := by
    simp [ended, withPrefix, withPrefixAux, hy_proc]
  have hnrst : awaitingRstClose [.received y] = false := by
    simp [awaitingRstClose, lastRxTx, hy_proc]
  have hpab : pendingAbort aNew [.received y] = false := by
    simp [pendingAbort]
  have howed : owedReplies aNew [.received y] = [.synAck] := by
    simp [owedReplies, withPrefix, withPrefixAux, owedStep, hy_proc, demandedReply, phase,
      established, peerSyn, rxs, ourSyns, txs]
  have hy_verd : y.d.verdict = .accept := by
    rcases hrecv.2.2.2.1 with h1 | ⟨_, hmiss⟩
    · rw [h1]; unfold rxEffect; simp [peerSyn, rxs, hy_syn, hy_proc]
    · unfold missingTs tsOkNow handshakeSeen at hmiss; simp [peerSyn, rxs] at hmiss
  have hy_tk : y.taken = true := by unfold Rx.taken; simp [hy_verd, hy_proc]
  have hrcv : receiveState aNew [.received y] =
      some { next := y.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
    simp [receiveState, withPrefix, withPrefixAux, receiveStep, receiveArrival, hy_tk, hy_fin, hest, hy_q]
  have hValid : ValidTraceUntimed cfgOf secret net tolPpm aNew [.received y] := by
    refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ConnectionPortsOk; simp
    · intro cap hc; rw [hsnd]; exact ⟨Nat.zero_le _, hCap cap hc⟩
    · simp [TimesOk]
    · simp [txs, Event.tx?]
    · simp [hos]
    · refine ⟨fun n => ?_, fun pe hpe => by simp [withPrefix, withPrefixAux] at hpe; subst hpe; trivial⟩
      cases n with
      | zero => simp [acksSpent, withPrefix, withPrefixAux]
      | succ _ => simp [acksSpent, withPrefix, withPrefixAux, rxs, Event.rx?]
    · intro pe hpe
      simp [withPrefix, withPrefixAux] at hpe
      subst hpe
      refine ⟨hAg, by simp [ended, withPrefix, withPrefixAux],
        by simp [awaitingRstClose, lastRxTx],
        by simp [pendingAbort],
        by simp [lastAck, ourFinSeq, txs],
        by simp [timeWait, peerFinSeq, receiveState, withPrefix, withPrefixAux],
        hrecv⟩
  have hsing_only : ∀ i (u : Entry M), ([Entry.received y m] : List (Entry M))[i]? = some u →
      i = 0 ∧ u = Entry.received y m := by
    intro i u hu
    cases i with
    | zero => simp at hu; exact ⟨rfl, hu.symm⟩
    | succ _ => simp at hu
  have hsing_ne : ∀ i (u : Entry M), ([Entry.received y m] : List (Entry M))[i]? = some u →
      u ≠ Entry.received y m → False := fun i u hu hne => hne (hsing_only i u hu).2
  have hsing_pref : ∀ (P : List (Entry M) × Entry M → Prop),
      P ([], Entry.received y m) → ∀ pe ∈ prefixes ([Entry.received y m] : List (Entry M)), P pe := by
    intro P hP pe hpe
    simp [prefixes, prefixesAux] at hpe; subst hpe; exact hP
  refine ⟨?_, ?_, howed, hend, hnrst, hpab, hph, hest, hos, hps, hrcv⟩
  · refine ⟨?_, ?_, hCfgV, hTsEq, by rw [hproj]; exact hValid,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; simp at hu; subst hu; trivial
    · intro i j hij u v hu hv
      have h1 := (hsing_only i u hu).1; have h2 := (hsing_only j v hv).1; omega
    · exact hsing_pref _ trivial
    · exact hsing_pref _ trivial
    · intro i _ _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro k _ _ hk; exact False.elim (hsing_ne k _ hk (by intro h; cases h))
    · intro i _ _ _ _ _ _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro i _ _ _ _ _ _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · exact ⟨fun j _ _ hj => False.elim (hsing_ne j _ hj (by intro h; cases h)),
        fun i _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h))⟩
    · intro i _ _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · exact hsing_pref _ trivial
    · exact ⟨hsing_pref _ trivial,
        fun i _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun _ _ _ _ _ _ _ _ _ j _ _ _ hj => False.elim (hsing_ne j _ hj (by intro h; cases h))⟩
    · intro i _ _ _ _ _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · exact hsing_pref _ trivial
    · exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ j _ _ _ hj => False.elim (hsing_ne j _ hj (by intro h; cases h)),
        fun _ _ _ _ _ _ _ _ _ _ _ k _ _ hk => False.elim (hsing_ne k _ hk (by intro h; cases h))⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ j _ _ _ hj; exact False.elim (hsing_ne j _ hj (by intro h; cases h))
    · exact ⟨fun i _ _ _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun i _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ j _ _ _ hj => False.elim (hsing_ne j _ hj (by intro h; cases h)),
        fun i _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h))⟩
    · intro i hi; simp at hi
    · intro i xr mr hi _ _
      obtain ⟨rfl, h1⟩ := hsing_only i _ hi
      obtain ⟨rfl, rfl⟩ := Entry.received.inj h1
      dsimp only; simp [proj, hest]
    · exact hsing_pref _ trivial
    · intro i _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · exact hsing_pref _ trivial
    · exact ⟨fun i _ _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun i _ _ _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h))⟩
    · intro _; exact hsing_pref _ trivial
    · exact ⟨fun i _ _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun i _ _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h))⟩
    · exact hsing_pref _ trivial
    · exact ⟨fun i _ _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun i _ _ _ _ _ _ _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun i xr mr hi hrep _ => by
          obtain ⟨rfl, _⟩ := hsing_only i _ hi
          simp [repairs, lossEpisode, prefixes, prefixesAux] at hrep,
        fun i xr mr hi hrep => by
          obtain ⟨rfl, _⟩ := hsing_only i _ hi
          simp [repairs, lossEpisode, prefixes, prefixesAux] at hrep,
        fun i _ _ _ xr mr hi hrep => by
          obtain ⟨rfl, _⟩ := hsing_only i _ hi
          simp [repairs, lossEpisode, prefixes, prefixesAux] at hrep,
        fun i _ _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun i _ _ _ _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h))⟩
    · intro _ j _ _ _ hj; exact False.elim (hsing_ne j _ hj (by intro h; cases h))
    · intro xr mr hx
      simp at hx; obtain ⟨rfl, rfl⟩ := hx
      intro hsome; rw [hy_rr] at hsome; cases hsome
    · exact hsing_pref _ trivial
    · exact hsing_pref _ trivial
    · exact hsing_pref _ trivial
    · exact hsing_pref _ (fun h => by simp at h)
    · exact hsing_pref _ trivial
    · intro i _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · exact hsing_pref _ trivial
    · exact ⟨fun i _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun i _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h))⟩
    · exact hsing_pref _ trivial
    · exact hsing_pref _ (fun _ _ => Or.inr ⟨rfl, rfl⟩)
    · exact ⟨fun i _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h)),
        fun i _ hi => False.elim (hsing_ne i _ hi (by intro h; cases h))⟩
    · intro i _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i xr mr hi hact
      obtain ⟨rfl, h1⟩ := hsing_only i _ hi
      obtain ⟨rfl, rfl⟩ := Entry.received.inj h1
      rw [hy_proc] at hact; cases hact
    · intro i _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro i xr mr hi _
      obtain ⟨rfl, h1⟩ := hsing_only i _ hi
      obtain ⟨rfl, rfl⟩ := Entry.received.inj h1
      dsimp only; simp [proj, hest]
    · intro i _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro i _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro i _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro i _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro i xr mr hi hrep
      obtain ⟨rfl, _⟩ := hsing_only i _ hi
      simp [repairs, lossEpisode, prefixes, prefixesAux] at hrep
    · intro i _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro i _ _ _ _ _ _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro i _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))
    · intro i _ hi; exact False.elim (hsing_ne i _ hi (by intro h; cases h))

#print axioms TcpLayerTopCloseArriveReopenRfc.peerFinSeq_eq_rcvNxt_sub_one
#print axioms TcpLayerTopCloseArriveReopenRfc.endpoint_snoc_reopen_old
#print axioms TcpLayerTopCloseArriveReopenRfc.endpoint_singleton_reopen_new

end TcpLayerTopCloseArriveReopenRfc
