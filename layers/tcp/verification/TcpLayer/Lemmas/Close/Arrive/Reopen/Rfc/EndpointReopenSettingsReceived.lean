import TcpSerialEquivalence
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.ReopenCarriedTransport
import TcpLayer.Lemmas.Data.Rfc.Rx.EndpointTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.UserTrace.EndpointTraceUntimedAndNoPendingSnocStatusOrSetting
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveReopenRfc

/-! # Pure `TcpProtoSpec` endpoint lemmas for RFC 6191 §2 `TIME-WAIT` reopen (Phase 3)

Zero Aeneas/Rust dependence. Provides:
* `peerFinSeq_eq_rcvNxt_sub_one`: on any valid protocol trace `p` with
  `receiveState a p = some rs` and `rs.finDone = true`, `peerFinSeq a p = some (rs.next - 1)`.
* `validTraceUntimed_snoc_reopen`: `ValidTraceUntimed` across `p ++ [.received x]`
  when `x.d.action = .reopen` in `TIME-WAIT`.
* `endpoint_snoc_reopen_old`: `EndpointTraceUntimed`, `NoPendingEndpointObligations`,
  `owedReplies = []`, `pendingAbort = false`, `ended = true`, `RetransmittedOnExpiry`,
  and `ActiveOpenSentOk` on the ended `TIME-WAIT` incarnation `tr ++ [.received x m]`.
* `endpoint_reopen_new`: `EndpointTraceUntimed`, `NoPendingEndpointObligations`,
  `owedReplies = [.synAck]`, `ended = false`, `awaitingRstClose = false`,
  `pendingAbort = false`, `phase = .synReceived`, `established = false`,
  `ourSyns = []`, `peerSyn = some y`, and `receiveState` on the fresh reopened
  incarnation carrying the settings and the accepted SYN.
-/

/-! ## `peerFinSeq` equals `rs.next - 1` whenever `rs.finDone = true` -/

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
            set ready := established a (p.take n ++ [.received r]) ||
              ((peerSyn (p.take n)).isSome && (ourFinSeq (p.take n)).isSome)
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
                                        by_cases hc2b : ((cfgOf secret).checkSynSentTsEcho = true ∧
                                            rm.seg.header.flags.ack = true ∧
                                            synSentUnsentEcho (cfgOf secret) (p.take m) rm = true)
                                        · simp only [hc2b, ↓reduceIte] at hact
                                          rw [hrm_proc] at hact
                                          cases hrf : rm.seg.header.flags.rst <;> simp [hrf] at hact
                                        · simp only [hc2b, ↓reduceIte] at hact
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
            let done := fin.any (fun f => lt32 f nxt)
            let position := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
            let discard := r.seg.header.flags.fin && added.contains position && (fin != old.fin) &&
              !done && !r.d.queued.contains position
            let retained := if discard then old.fin.filter (le32 nxt) else fin
            change (done = true →
                retained.filter (fun f => done || r.d.queued.contains f) = some (nxt - 1)) ∧
              (done = false →
                ∀ f, retained.filter (fun f => done || r.d.queued.contains f) = some f →
                  le32 nxt f = true)
            suffices base : (done = true →
                fin.filter (fun f => done || r.d.queued.contains f) = some (nxt - 1)) ∧
              (done = false →
                ∀ f, fin.filter (fun f => done || r.d.queued.contains f) = some f →
                  le32 nxt f = true) by
              refine ⟨fun completed => ?_, fun pending f hf => ?_⟩
              · have keep : discard = false := by simp [discard, completed]
                simpa only [retained, keep, Bool.false_eq_true, ↓reduceIte] using base.1 completed
              · by_cases discarded : discard = true
                · simp only [retained, discarded, ↓reduceIte] at hf
                  exact (Option.filter_eq_some_iff.mp (Option.filter_eq_some_iff.mp hf).1).2
                · simp only [retained, discarded, Bool.false_eq_true, ↓reduceIte] at hf
                  exact base.2 pending f hf
            dsimp only [done]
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

theorem not_outstanding_lt32_self {st : SndState} {y : UInt32}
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

private theorem acksNew_reopen (a : Agreed) (p : List Event) (x : Rx) (hreop : x.d.action = .reopen) :
    acksNew a p x = false := by
  unfold acksNew
  rw [sndState_snoc_reopen a p x hreop]
  exact le32_not_lt32 (by unfold le32; simp)

theorem repairs_reopen {M : Type} (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (hreop : x.d.action = .reopen) : repairs a tr x = false := by
  unfold repairs
  cases (lossEpisode a tr).1 <;> simp [acksNew_reopen a (proj tr) x hreop]

/-! ## `EndpointTraceUntimed` and `RowMatchesInc` facts on the fresh reopened incarnation -/

/-- Carried application settings form a valid prefix of the reopened log. -/
theorem endpoint_reopen_settings_prefix {cookie : Bool}{Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (hcfg : cfg.Valid) (hts : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a [])
    (hsettings : ∀ e ∈ tr, e.setting = true) (htimes : EntryTimesOk tr) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr true (cookie := cookie) ∧
      NoPendingEndpointObligations cfg a tr true (cookie := cookie) := by
  induction tr using List.reverseRecOn with
  | nil =>
    constructor
    · simp [EndpointTraceUntimed, ShapeOk, EntryTimesOk, proj, hcfg, hts, hvalid,
        RttClearOk, RetransmitTimingOkFor, RetransmitTimingOk, TimeoutResendOk, RttSamplesOk, RttPerRttOk, RttPerRttOkWith,
        R1Ok, R2Ok, TimeoutCloseOk, KeepAliveOk, CongestionRecordsOk, CaPerRttOk,
        CwndBoundOk, EceTimerOk, EcnResponseOk, CwndReducedOk, CloseReportOk,
        UrgentReportOk, SendUrgentOk, WindowUpdateBackedOk, UserCallsStateOk, OpenOk,
        PushOk, IcmpOk, IcmpPathMtuOk, IpFieldsOk, LossRecoveryOk, RecoveryRoundOk, LocalAddressOk,
        ReturnRouteFromOptionOk, SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk,
        ReceiveDataOk, AbortCloseOk, RefusedOk, CloseCallOk, LossDetectedOk, SynRequiresOpenOk,
        UserTimeoutOk, ReportSoundOk, TimestampOfferOk, TimestampOfferOkWith, ChallengeThrottleOk, IsnClockDrivenOk, IsnClockDrivenOkWith,
        OrphanCloseOk, prefixes, prefixesAux]
    · simp [NoPendingEndpointObligations, PendingRttSamplesOkWith]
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
      exact TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_setting_or_release
        cfgOf secret net tolPpm cfg a tr true t c htr hno hwhen (Or.inl hc) (by
          intro h
          subst c
          simp [Entry.setting, UserCall.isSetting] at hsetting)
    | _ => simp [Entry.setting] at hsetting

/-- The accepted SYN extends the log of settings carried into a reopened connection. -/
theorem endpoint_reopen_settings_received {cookie : Bool}{Secret Message : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (y : Rx) (m : RecvMore)
    (hcfg : cfg.Valid) (hts : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (hempty : ValidTraceUntimed cfgOf secret net tolPpm a [])
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a [.received y])
    (hsettings : ∀ e ∈ tr, e.setting = true) (htimes : EntryTimesOk tr)
    (hwhen : ∀ e ∈ tr, e.time ≤ y.t)
    (hprocess : y.d.action = .process) (hactive : y.d.activeOpen = false)
    (hreopen : y.d.reopen = true)
    (hestablished : established a [.received y] = false)
    (hlocal : m.localAddress = net.localAddress) (hroute : y.arrival.returnRoute = none)
    (hthrottle : y.d.throttled = false) (hhost : y.d.hostThrottled = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received y m]) true (cookie := cookie) ∧
      NoPendingEndpointObligations cfg a (tr ++ [.received y m]) true (cookie := cookie) := by
  have ⟨htr, hno⟩ := endpoint_reopen_settings_prefix (cookie := cookie) cfgOf secret net tolPpm cfg a tr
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
      ?_ hlocal ?_ habort ?_ ?_ ?_ ?_
    · rintro (waiting | ⟨_, _, reset⟩)
      · simp [hproj, timeWait, peerFinSeq, receiveState, withPrefix, withPrefixAux] at waiting
      · rw [hprocess] at reset
        cases reset
    · simp [ChallengeArrivalOk, hthrottle, hhost]
    · simp [hproj, ended, withPrefix, withPrefixAux]
    · simpa [hproj] using hvalid
    · simp [hroute]
    · exact fun _ _ => .inr (.inl ⟨rfl, List.all_eq_true.mpr hsettings⟩)
    · exact fun _ _ _ => ⟨hactive.trans (openedActively_of_settings tr hsettings).symm,
        by rw [hreopen, List.all_eq_true.mpr hsettings]; rfl⟩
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
      have hnsync := phase_ne_synchronized_of_no_fin hestablished rfl
      simp [htake, hproj, hnsync]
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

#print axioms TcpLayerTopCloseArriveReopenRfc.peerFinSeq_eq_rcvNxt_sub_one
end TcpLayerTopCloseArriveReopenRfc
