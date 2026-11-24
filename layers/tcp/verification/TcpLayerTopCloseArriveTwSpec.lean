import TcpLayerTopCloseArriveTwRfc
import TcpLayerTopCloseArriveCommon

/-! # Phase 3 (close): pure RFC helpers and total Aeneas `*_spec` lemmas for non-reopen `TIME-WAIT` arrivals

1. Pure RFC helpers:
   * `receiveState_isSome_iff_peerSyn_of_valid`: under `ValidTraceUntimed`,
     `(receiveState a p).isSome = (peerSyn p).isSome`.
   * `peerFinSeq_eq_next_sub_one`: once `rs.finDone = true`, `peerFinSeq a p = some (rs.next - 1)`.
   * `acceptable_false_of_finSeq_eq_prev`: a FIN with `finSeqOf seg = rcvNxt - 1` is never acceptable.
   * `finSeqOf_eq_prev_iff_lifted`: connects `time_wait_again`'s `lifted + text + 1 = recv.next`
     with `finSeqOf seg = UInt32.ofNat recv.next.val - 1`.
   * `agreed_shifts_and_tsOk_of_settled`: when `handshakeSeen = true` and
     `crossingSyns = true → crossingOptionsSettled = true`, `rcvShiftNow = a.rcvShift`,
     `sndShiftNow = a.sndShift`, and `tsOkNow = a.tsOk`.
   * `lift_seq_le_lastAckSent_iff_le32`: aligns Rust's `lift_seq recv.next seg.seq ≤ last_ack_sent`
     with `TcpProtoSpec.le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat last_ack_sent.val)` on
     acceptable segments.
   * `ackAction_tw_iff`: aligns `arrive_ack`'s `ack < low || ack > max` check in `TimeWait`
     (`una = max`) with `TcpProtoSpec.ackAction true false`.
2. Total named-projection Aeneas `*_spec` lemmas for non-reopen `TimeWait` arrivals:
   * `ingest_sack_tw_spec`, `note_rx_ack_window_spec`, `note_timestamp_spec`,
     `owe_challenge_ack_spec`, `paws_rejects_fields_spec`, `paws_rejects_spec`,
     `reset_tw_spec`, `arrive_reset_tw_spec`, `arrive_ack_tw_spec`, `arrive_text_tw_spec`,
     `arrive_open_eq_general_of_tw`, `arrive_open_general_tw_spec`, `arrive_open_with_tw_spec`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveCommon
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwSpec

/-! ## Section 1: Pure RFC helpers -/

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
        have : (b - a).toBitVec.toNat = (b - a).toNat := rfl; omega))
      exact heq (by calc a = 0 + a := (UInt32.zero_add a).symm
        _ = (b - a) + a := by rw [hba]
        _ = b := UInt32.sub_add_cancel b a)

private theorem not_le32_add_one (f : UInt32) : le32 (f + 1) f = false := by
  cases h : le32 (f + 1) f
  · rfl
  · exfalso
    have hlt := (le32_iff_sub_lt (f + 1) f).mp h
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hf : f.toNat < 4294967296 := f.toNat_lt
    have hsub : (f - (f + 1)).toNat = 4294967295 := by
      rw [UInt32.toNat_sub, UInt32.toNat_add, h1]; omega
    omega

private theorem le32_add_one_of_ne {n f : UInt32} (hle : le32 n f = true) (hne : n ≠ f) :
    le32 (n + 1) f = true := by
  have hlt := (le32_iff_sub_lt n f).mp hle
  have hpos : 0 < (f - n).toNat := by
    by_contra h0
    have hz : (0 : UInt32).toBitVec.toNat = 0 := by decide
    have hfn : f - n = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      have : (f - n).toBitVec.toNat = (f - n).toNat := rfl; omega))
    exact hne (by calc n = 0 + n := (UInt32.zero_add n).symm
      _ = (f - n) + n := by rw [hfn]
      _ = f := UInt32.sub_add_cancel f n)
  rw [le32_iff_sub_lt]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hf : f.toNat < 4294967296 := f.toNat_lt
  have hn : n.toNat < 4294967296 := n.toNat_lt
  rw [UInt32.toNat_sub, UInt32.toNat_add, h1] at *
  omega

private theorem consumePositions_fin_inv (qs : List UInt32) (f : UInt32)
    (hqs : ∀ y ∈ qs, le32 y f = true) :
    ∀ fuel n, le32 n f = true →
      let n' := consumePositions fuel n qs
      (lt32 f n' = true → f = n' - 1) ∧
      (lt32 f n' = false → le32 n' f = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hle
    dsimp only [consumePositions]
    refine ⟨fun hlt => ?_, fun _ => hle⟩
    exfalso
    have h1 := (le32_iff_sub_lt n f).mp hle
    have h2 := (lt32_iff_sub_pos_lt f n).mp hlt
    have hf : f.toNat < 4294967296 := f.toNat_lt
    have hn : n.toNat < 4294967296 := n.toNat_lt
    rw [UInt32.toNat_sub] at h1 h2
    omega
  | succ k ih =>
    intro n hle
    dsimp only [consumePositions]
    cases hc : qs.contains n
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hlt => ?_, fun _ => hle⟩
      exfalso
      have h1 := (le32_iff_sub_lt n f).mp hle
      have h2 := (lt32_iff_sub_pos_lt f n).mp hlt
      have hf : f.toNat < 4294967296 := f.toNat_lt
      have hn : n.toNat < 4294967296 := n.toNat_lt
      rw [UInt32.toNat_sub] at h1 h2
      omega
    · simp only [↓reduceIte]
      by_cases hnf : n = f
      · subst hnf
        have hnot_in : qs.contains (n + 1) = false := by
          cases h1 : qs.contains (n + 1)
          · rfl
          · exfalso
            have hmem : n + 1 ∈ qs := List.contains_iff_mem.mp h1
            have hbad := hqs (n + 1) hmem
            rw [not_le32_add_one] at hbad; cases hbad
        have hstop : consumePositions k (n + 1) qs = n + 1 := by
          cases k with
          | zero => rfl
          | succ k' => dsimp only [consumePositions]; rw [hnot_in]; rfl
        rw [hstop]
        refine ⟨fun _ => ?_, fun hlt => ?_⟩
        · apply UInt32.toNat_inj.mp
          have h1 : (1 : UInt32).toNat = 1 := rfl
          have hn : n.toNat < 4294967296 := n.toNat_lt
          rw [UInt32.toNat_sub, UInt32.toNat_add, h1]; omega
        · exfalso
          have hlt1 : lt32 n (n + 1) = true := by
            rw [lt32_iff_sub_pos_lt]
            have h1 : (1 : UInt32).toNat = 1 := rfl
            have hn : n.toNat < 4294967296 := n.toNat_lt
            rw [UInt32.toNat_sub, UInt32.toNat_add, h1]; omega
          rw [hlt1] at hlt; cases hlt
      · exact ih (n + 1) (le32_add_one_of_ne hle hnf)

private def RcvFinInv (st : Option ReceiveState) : Prop :=
  match st with
  | none => True
  | some rs =>
    (rs.finDone = true → rs.fin = some (rs.next - 1)) ∧
    (rs.finDone = false → ∀ f, rs.fin = some f → le32 rs.next f = true)

private theorem withPrefix_snoc_spec (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  have haux : ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
    intro acc xs; induction xs generalizing acc with
    | nil => simp [withPrefixAux]
    | cons u v ihv =>
      simp only [List.cons_append, withPrefixAux, ihv (acc ++ [u]), List.append_assoc,
        List.singleton_append, List.nil_append]
  simpa [withPrefix] using haux [] p

private theorem peerSyn_snoc (pre : List Event) (e : Event) :
    peerSyn (pre ++ [e]) =
      match peerSyn pre with
      | some r => some r
      | none =>
        match e with
        | .received r => if r.seg.isSyn && r.d.action == .process then some r else none
        | _ => none := by
  unfold peerSyn rxs
  rw [List.filterMap_append, List.find?_append]
  cases (pre.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | some r => rfl
  | none => cases e <;> simp [Event.rx?]

/-- Under `EventOk` on every prefix, `receiveState` becomes `some` at the exact
event where `peerSyn` becomes `some`. -/
theorem receiveState_isSome_iff_peerSyn_of_valid {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe) :
    (receiveState a p).isSome = (peerSyn p).isSome := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    have hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net (cfgOf secret) a pe := fun pe hpe =>
      hEvs pe (by rw [withPrefix_snoc_spec]; exact List.mem_append_left _ hpe)
    have hih := ih hpre_evs
    have hev_last : EventOk net (cfgOf secret) a (pre, e) :=
      hEvs (pre, e) (by rw [withPrefix_snoc_spec]; exact List.mem_append_right _ (List.mem_cons_self ..))
    have hstep : receiveState a (pre ++ [e]) = receiveStep a (receiveState a pre) (pre, e) := by
      unfold receiveState; rw [withPrefix_snoc_spec, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep, peerSyn_snoc]
    cases hps : peerSyn pre with
    | some r0 =>
      rw [hps] at hih
      cases hrs : receiveState a pre with
      | none => rw [hrs] at hih; cases hih
      | some rs =>
        cases e with
        | received r =>
          dsimp only [receiveStep, receiveArrival]
          cases r.taken
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
            cases rs.finDone <;> simp
        | sent _ => simp [receiveStep]
        | closed _ _ => simp [receiveStep]
        | cwndReduced _ => simp [receiveStep]
        | pathMtuReduced _ _ => simp [receiveStep]
        | pathMtuConfirmed _ _ => simp [receiveStep]
        | pathProbeRequested _ _ _ => simp [receiveStep]
    | none =>
      rw [hps] at hih
      have hrs : receiveState a pre = none := by
        cases h : receiveState a pre with
        | none => rfl
        | some _ => rw [h] at hih; cases hih
      rw [hrs]
      cases e with
      | sent _ => simp [receiveStep]
      | closed _ _ => simp [receiveStep]
      | cwndReduced _ => simp [receiveStep]
      | pathMtuReduced _ _ => simp [receiveStep]
      | pathMtuConfirmed _ _ => simp [receiveStep]
      | pathProbeRequested _ _ _ => simp [receiveStep]
      | received r =>
        have hrecv := hev_last.2.2.2.2.2.2
        have hv := hrecv.2.2.2.1
        have hrx_eff : (rxEffect a (tsState a pre) pre r).1 =
            if r.seg.isSyn && r.d.action == .process then .accept else .outsideWindow := by
          unfold rxEffect
          simp only [hps, Option.isNone_none, ↓reduceIte]
          split <;> rfl
        have htk_eq : r.taken = (r.seg.isSyn && r.d.action == .process) := by
          unfold Rx.taken
          rcases hv with hv1 | ⟨_, hm⟩
          · rw [hv1, hrx_eff]
            cases hcond : (r.seg.isSyn && r.d.action == .process)
            · simp
            · have ha := (Bool.and_eq_true _ _ |>.mp hcond).2
              simp [ha]
          · unfold missingTs tsOkNow handshakeSeen at hm
            simp [hps] at hm
        dsimp only [receiveStep, receiveArrival]
        rw [htk_eq]
        cases (r.seg.isSyn && r.d.action == .process) <;> simp

private theorem receiveArrival_finInv_core (a : Agreed) (pre : List Event) (r : Rx)
    (st : Option ReceiveState) (hinv : RcvFinInv st)
    (htk : r.taken = true)
    (hadded_le : ∀ y ∈ receivePositions a pre r,
      le32 (st.getD { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }).next y = true) :
    RcvFinInv ((receiveArrival a pre st r).map fun q =>
      { q with queued := r.d.queued,
               fin := q.fin.filter (fun f => q.finDone || r.d.queued.contains f) }) := by
  unfold receiveArrival
  simp only [htk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  set old := st.getD { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }
  have hold_inv : RcvFinInv (some old) := by
    cases st with
    | none => dsimp only [old]; simp [RcvFinInv]
    | some rs => dsimp only [old]; exact hinv
  cases hdone : old.finDone
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
    set fin :=
      if r.seg.header.flags.fin && (receivePositions a pre r).contains
          (r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)) then
        let newF := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
        match old.fin with
        | some f => some (if lt32 newF f then newF else f)
        | none => some newF
      else old.fin
    have hfin_le : ∀ f, fin = some f → le32 old.next f = true := by
      intro f hf
      dsimp only [fin] at hf
      split at hf
      · rename_i hcond
        have hmem : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) ∈ receivePositions a pre r := by
          have hc2 := (Bool.and_eq_true _ _ |>.mp hcond).2
          exact List.contains_iff_mem.mp hc2
        cases hof : old.fin with
        | none =>
          rw [hof] at hf; obtain rfl := Option.some.inj hf
          exact hadded_le _ hmem
        | some f0 =>
          rw [hof] at hf; obtain rfl := Option.some.inj hf
          split
          · exact hadded_le _ hmem
          · exact hold_inv.2 hdone f0 hof
      · exact hold_inv.2 hdone f hf
    suffices ∀ (fin0 : Option UInt32), (∀ f, fin0 = some f → le32 old.next f = true) →
        let qs := (old.queued ++ receivePositions a pre r).filter fun y =>
          le32 old.next y && (match fin0 with | none => true | some f => le32 y f)
        let n := if established a (pre ++ [.received r]) then consumePositions qs.length old.next qs else old.next
        let q : ReceiveState :=
          { next := n, queued := qs.filter (fun y => le32 n y), fin := fin0,
            finDone := fin0.any (fun f => lt32 f n) }
        RcvFinInv (some
          { q with
            queued := r.d.queued,
            fin := q.fin.filter (fun f => q.finDone || r.d.queued.contains f) }) from
      this fin hfin_le
    intro fin0 hfin0_le
    cases fin0 with
    | none =>
      exact ⟨(fun h => by cases h), (fun _ _ hf => by cases hf)⟩
    | some f =>
      have hle_nf : le32 old.next f = true := hfin0_le f rfl
      set qs := (old.queued ++ receivePositions a pre r).filter fun y => le32 old.next y && le32 y f
      have hqs_le : ∀ y ∈ qs, le32 y f = true := by
        intro y hy
        dsimp only [qs] at hy
        rw [List.mem_filter] at hy
        exact (Bool.and_eq_true _ _ |>.mp hy.2).2
      set n := if established a (pre ++ [.received r]) then consumePositions qs.length old.next qs else old.next
      have hn_inv : (lt32 f n = true → f = n - 1) ∧ (lt32 f n = false → le32 n f = true) := by
        dsimp only [n]
        split
        · exact consumePositions_fin_inv qs f hqs_le qs.length old.next hle_nf
        · exact consumePositions_fin_inv qs f hqs_le 0 old.next hle_nf
      dsimp only [RcvFinInv, Option.any_some]
      refine ⟨fun hlt => ?_, fun hnl f' hf' => ?_⟩
      · simp only [hlt, Bool.true_or, Option.filter_some, ↓reduceIte, Option.some.injEq]
        exact hn_inv.1 hlt
      · simp only [Option.filter_eq_some_iff, Option.some.injEq] at hf'
        obtain ⟨rfl, _⟩ := hf'
        exact hn_inv.2 hnl
  · simp only [↓reduceIte, Option.map_some, RcvFinInv]
    have h1 := hold_inv.1 hdone
    exact ⟨fun _ => by simp [hdone, h1], fun h => by rw [hdone] at h; cases h⟩

private theorem receiveState_finInv_of_valid {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe) :
    RcvFinInv (receiveState a p) := by
  induction p using List.reverseRecOn with
  | nil => trivial
  | append_singleton pre e ih =>
    have hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net (cfgOf secret) a pe := fun pe hpe =>
      hEvs pe (by rw [withPrefix_snoc_spec]; exact List.mem_append_left _ hpe)
    have hinv_pre := ih hpre_evs
    have hev_last : EventOk net (cfgOf secret) a (pre, e) :=
      hEvs (pre, e) (by rw [withPrefix_snoc_spec]; exact List.mem_append_right _ (List.mem_cons_self ..))
    have hisSome_pre := receiveState_isSome_iff_peerSyn_of_valid hpre_evs
    have hstep : receiveState a (pre ++ [e]) = receiveStep a (receiveState a pre) (pre, e) := by
      unfold receiveState; rw [withPrefix_snoc_spec, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep]
    cases e with
    | sent t =>
      dsimp only [receiveStep]
      cases hrs : receiveState a pre with
      | none => trivial
      | some rs =>
        rw [hrs] at hinv_pre
        exact hinv_pre
    | closed _ _ => exact hinv_pre
    | cwndReduced _ => exact hinv_pre
    | pathMtuReduced _ _ => exact hinv_pre
    | pathMtuConfirmed _ _ => exact hinv_pre
    | pathProbeRequested _ _ _ => exact hinv_pre
    | received r =>
      dsimp only [receiveStep]
      cases htk : r.taken
      · unfold receiveArrival
        simp only [htk, Bool.not_false, ↓reduceIte]
        cases hrs : receiveState a pre with
        | none => trivial
        | some rs =>
          rw [hrs] at hinv_pre
          dsimp only [Option.map_some, RcvFinInv]
          refine ⟨fun hd => ?_, fun hnd f hf => ?_⟩
          · have h1 := hinv_pre.1 hd
            simp [hd, h1]
          · simp only [Option.filter_eq_some_iff] at hf
            exact hinv_pre.2 hnd f hf.1
      · refine receiveArrival_finInv_core a pre r (receiveState a pre) hinv_pre htk ?_
        have hrecv := hev_last.2.2.2.2.2.2
        have hlen_lt : r.seg.segLen < 2 ^ 31 := by
          have hrec := hrecv.1
          have hmax : r.bytes.length ≤ maxSegmentLen net := hrec.2.1
          have hdata_eq : r.seg.data = payload r.bytes := hrec.2.2.2.2.2.2.1
          have hdata_le : r.seg.data.length ≤ r.bytes.length := by
            rw [hdata_eq]; unfold payload; simp [List.length_drop]
          have hms : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
          unfold Segment.segLen
          cases r.seg.header.flags.syn <;> cases r.seg.header.flags.fin <;> simp <;> omega
        intro y hy
        unfold receivePositions at hy
        rw [List.mem_filter] at hy
        obtain ⟨hym, hyf⟩ := hy
        cases hps : (peerSyn pre).isNone
        · simp only [hps, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hyf
          have hps_s : (peerSyn pre).isSome = true := by
            cases h0 : peerSyn pre <;> simp [h0] at hps ⊢
          have hsy : synced a pre = true := by
            unfold synced phase
            cases established a pre <;> cases (ourFinSeq pre).isSome <;> simp [hps_s]
          have hrn_ok := (hrecv.2.2.2.2.2.2.2.2.2.2 hsy).2.1
          unfold RcvNxtOk at hrn_ok
          cases hrs : receiveState a pre with
          | none =>
            rw [hrs, hps_s] at hisSome_pre; cases hisSome_pre
          | some rs =>
            rw [hrs] at hrn_ok
            simp only [Option.getD_some]
            rw [← hrn_ok]; exact hyf.1
        · simp only [hps, ↓reduceIte, bne_iff_ne] at hyf
          have hnone : receiveState a pre = none := by
            have hps_f : (peerSyn pre).isSome = false := by
              cases h0 : peerSyn pre <;> simp [h0] at hps ⊢
            rw [hps_f] at hisSome_pre
            cases h0 : receiveState a pre with
            | none => rfl
            | some _ => rw [h0] at hisSome_pre; cases hisSome_pre
          rw [hnone]; simp only [Option.getD_none]
          rw [List.mem_map] at hym
          obtain ⟨i, hi, rfl⟩ := hym
          have hilt : i < r.seg.segLen := List.mem_range.mp hi
          have hi0 : i ≠ 0 := by
            intro h0; subst h0; exact hyf (by simp)
          rw [le32_iff_sub_lt]
          have hsz : UInt32.size = 4294967296 := rfl
          have h1 : (1 : UInt32).toNat = 1 := rfl
          have hseq : r.seg.header.seq.toNat < 4294967296 := r.seg.header.seq.toNat_lt
          have hi_tn : (UInt32.ofNat i).toNat = i := UInt32.toNat_ofNat_of_lt' (by omega)
          rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add, hi_tn, h1]
          omega

/-- Once the peer's FIN has been consumed (`rs.finDone = true`) on a valid trace,
`peerFinSeq a p = some (rs.next - 1)`. -/
theorem peerFinSeq_eq_next_sub_one {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe)
    (hrs : receiveState a p = some rs) (hfin : rs.finDone = true) :
    peerFinSeq a p = some (rs.next - 1) := by
  have hinv := receiveState_finInv_of_valid hEvs
  rw [hrs] at hinv
  unfold peerFinSeq
  rw [hrs, Option.bind_some]
  simp only [hfin, ↓reduceIte]
  exact hinv.1 hfin

/-- A FIN whose sequence position equals `rcvNxt - 1` is never acceptable under Table 6. -/
theorem acceptable_false_of_finSeq_eq_prev {seg : Segment} {rcvNxt : UInt32} {w : Nat}
    (hf : seg.header.flags.fin = true) (hsyn : seg.header.flags.syn = false)
    (hdata : seg.data.length ≤ 65535) (hw : w ≤ 1073741824)
    (heq : finSeqOf seg = rcvNxt - 1) :
    acceptable rcvNxt w seg = false := by
  have hlen : seg.segLen = seg.data.length + 1 := by
    unfold Segment.segLen; simp [hsyn, hf]
  have hlen_ne : seg.segLen ≠ 0 := by omega
  have hfin_seq : finSeqOf seg = seg.header.seq + UInt32.ofNat seg.data.length := by
    unfold finSeqOf; rw [hlen]; simp
  have hsz : UInt32.size = 4294967296 := rfl
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hseq_lt : seg.header.seq.toNat < 4294967296 := seg.header.seq.toNat_lt
  have hrn_lt : rcvNxt.toNat < 4294967296 := rcvNxt.toNat_lt
  have hend_eq : seg.header.seq + UInt32.ofNat seg.segLen - 1 = rcvNxt - 1 := by
    rw [← heq, hfin_seq, hlen]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega), h1]
    omega
  unfold acceptable
  simp only [hlen_ne, ↓reduceIte]
  by_cases hw0 : w = 0
  · simp [hw0]
  · simp only [hw0, ↓reduceIte, TcpLayerAcceptable.inRange32_eq, hend_eq, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, Nat.not_lt]
    have hprev_tn : (rcvNxt - 1).toNat = (rcvNxt.toNat + 4294967295) % 4294967296 := by
      rw [UInt32.toNat_sub, h1]; omega
    have hfin_tn : (seg.header.seq + UInt32.ofNat seg.data.length).toNat =
        (seg.header.seq.toNat + seg.data.length) % 4294967296 := by
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]
    have heq_tn : (seg.header.seq.toNat + seg.data.length) % 4294967296 =
        (rcvNxt.toNat + 4294967295) % 4294967296 := by
      rw [← hfin_tn, ← hprev_tn, ← hfin_seq, heq]
    constructor
    · omega
    · rw [hprev_tn]; omega

/-- Equivalence between `time_wait_again`'s lifted FIN check (`lifted + text + 1 = next`)
and `restartsTimeWait`'s wire FIN check (`finSeqOf seg = UInt32.ofNat next.val - 1`). -/
theorem finSeqOf_eq_prev_iff_lifted {seg : Segment} {next lifted : U64} {sg_seq : U32} {text : Usize}
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < seq.LIMIT.val)
    (hf : seg.header.flags.fin = true) (hsyn : seg.header.flags.syn = false)
    (hdata : seg.data.length ≤ 65535)
    (hseq : seg.header.seq.toNat = sg_seq.val) (htext : seg.data.length = text.val)
    (hlift : seq.lift_seq next sg_seq = ok lifted) :
    lifted.val + text.val + 1 = next.val ↔ finSeqOf seg = UInt32.ofNat next.val - 1 := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hsz : UInt32.size = 4294967296 := rfl
  obtain ⟨l', hl', hlv⟩ := ok_of_spec (lift_seq_spec next sg_seq (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_seq.val < 4294967296 := by scalar_tac
  have hfin_seq : finSeqOf seg = seg.header.seq + UInt32.ofNat seg.data.length := by
    unfold finSeqOf Segment.segLen; simp [hsyn, hf]
  have hfin_tn : (finSeqOf seg).toNat = (sg_seq.val + text.val) % 4294967296 := by
    rw [hfin_seq, UInt32.toNat_add, hseq, htext, UInt32.toNat_ofNat_of_lt' (by omega)]
  have hprev_tn : (UInt32.ofNat next.val - 1).toNat = (next.val % 4294967296 + 4294967295) % 4294967296 := by
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hn : (UInt32.ofNat next.val).toNat = next.val % 4294967296 := by simp
    rw [UInt32.toNat_sub, hn, h1]; omega
  rw [hlv]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  constructor
  · intro heq
    apply UInt32.toNat_inj.mp
    rw [hfin_tn, hprev_tn]
    split at heq <;> omega
  · intro heq
    have htn := congrArg UInt32.toNat heq
    rw [hfin_tn, hprev_tn] at htn
    split <;> omega

/-- When `handshakeSeen = true` and any crossed handshake has settled its options,
`rcvShiftNow`, `sndShiftNow`, and `tsOkNow` equal the agreed `a.rcvShift`, `a.sndShift`, `a.tsOk`. -/
theorem agreed_shifts_and_tsOk_of_settled {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed}
    (hAg : AgreedOk v r p a) (hhs : handshakeSeen p = true)
    (hSet : crossingSyns p = true → crossingOptionsSettled p = true) :
    rcvShiftNow a p = a.rcvShift ∧ sndShiftNow a p = a.sndShift ∧ tsOkNow a p = a.tsOk := by
  have ⟨hws, hts⟩ := hAg.2 hhs
  cases hcs : crossingSyns p
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hws hts
    refine ⟨?_, ?_, ?_⟩
    · unfold rcvShiftNow
      rcases hws with ⟨⟨hr0, _⟩, _⟩ | ⟨_, ⟨ps, hps, sc, hsc, _⟩, hours⟩
      · rw [hr0]; split <;> rfl
      · have hws_seen : windowScaleSeen p = true := by
          unfold windowScaleSeen
          rw [Bool.and_eq_true]
          exact ⟨hours, List.any_eq_true.mpr ⟨ps, hps, by cases h : ps.wsValues <;> simp_all⟩⟩
        simp [hhs, hws_seen]
    · unfold sndShiftNow
      rcases hws with ⟨⟨_, hs0⟩, _⟩ | ⟨_, ⟨ps, hps, sc, hsc, _⟩, hours⟩
      · rw [hs0]; split <;> rfl
      · have hws_seen : windowScaleSeen p = true := by
          unfold windowScaleSeen
          rw [Bool.and_eq_true]
          exact ⟨hours, List.any_eq_true.mpr ⟨ps, hps, by cases h : ps.wsValues <;> simp_all⟩⟩
        simp [hhs, hws_seen]
    · unfold tsOkNow
      rcases hts with ⟨hf, _⟩ | ⟨ht, hth, hou⟩
      · simp [hf]
      · simp [hhs, ht, hth, hou]
  · have hcos := hSet hcs
    simp only [hcs, ↓reduceIte] at hws hts
    refine ⟨?_, ?_, ?_⟩
    · unfold rcvShiftNow
      cases hws_seen : windowScaleSeen p
      · simp only [hws_seen, Bool.false_eq_true, ↓reduceIte, hcos] at hws
        simp [hhs, hws_seen, hws.1]
      · simp [hhs, hws_seen]
    · unfold sndShiftNow
      cases hws_seen : windowScaleSeen p
      · simp only [hws_seen, Bool.false_eq_true, ↓reduceIte, hcos] at hws
        simp [hhs, hws_seen, hws.2]
      · simp [hhs, hws_seen]
    · unfold tsOkNow
      cases htb : ((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
          (ourSyns p).any (fun o => !o.tsValues.isEmpty))
      · simp only [htb, Bool.false_eq_true, ↓reduceIte, hcos] at hts
        simp [hts]
      · simp only [htb, ↓reduceIte] at hts
        obtain ⟨ht1, ht2⟩ := Bool.and_eq_true _ _ |>.mp htb
        simp [hhs, hts, ht1, ht2]

/-- On an acceptable segment (with `las ≤ next` and `next + w - las ≤ 2^30`),
`lift_seq next seg.seq ≤ last_ack_sent` is identical to `le32 seg.seq (UInt32.ofNat las)`. -/
theorem lift_seq_le_lastAckSent_iff_le32 {seg : Segment} {next las pos : U64} {sg_seq : U32} {w : Nat}
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < seq.LIMIT.val)
    (hW : w ≤ 1073741824) (hL : seg.segLen ≤ 65537)
    (hLas1 : las.val ≤ next.val) (hLas2 : next.val + w - las.val ≤ 1073741824)
    (hAcc : acceptable (UInt32.ofNat next.val) w seg = true)
    (hseq : seg.header.seq.toNat = sg_seq.val)
    (hlift : seq.lift_seq next sg_seq = ok pos) :
    decide (pos.val ≤ las.val) = le32 seg.header.seq (UInt32.ofNat las.val) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨l', hl', hlv⟩ := ok_of_spec (lift_seq_spec next sg_seq (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_seq.val < 4294967296 := by scalar_tac
  have hlayer := TcpLayerAcceptable.layerOk_eq next.val w sg_seq.val seg.segLen
    hB hsg_lt hW (by omega) seg hseq rfl
  rw [hAcc] at hlayer
  have hpos_bounds : next.val - 65537 ≤ pos.val ∧ pos.val ≤ next.val + w := by
    rw [hlv]
    unfold TcpLayerAcceptable.layerOk at hlayer
    by_cases hL0 : seg.segLen = 0
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp [hW0] at hlayer
      · simp only [hW0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hlayer
        rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hpos_mod : pos.val % 4294967296 = sg_seq.val := by
    rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have hsub_tn : (UInt32.ofNat las.val - seg.header.seq).toNat =
      (las.val % 4294967296 + 4294967296 - sg_seq.val) % 4294967296 := by
    have h1 : (UInt32.ofNat las.val).toNat = las.val % 4294967296 := by simp
    rw [UInt32.toNat_sub, h1, hseq]; omega
  by_cases hle : pos.val ≤ las.val
  · rw [decide_eq_true hle]
    symm; rw [le32_iff_sub_lt, hsub_tn]
    omega
  · rw [decide_eq_false hle]
    symm
    cases h : le32 seg.header.seq (UInt32.ofNat las.val)
    · rfl
    · exfalso
      have hlt := (le32_iff_sub_lt _ _).mp h
      rw [hsub_tn] at hlt
      omega

/-- Exact alignment between `arrive_ack`'s RFC 5961 §5.2 window check in `TimeWait` (`una = max`)
and `TcpProtoSpec.ackAction true false`. -/
theorem ackAction_tw_iff {una maxW ack : U64} {sg_ack : U32} {s_ack : UInt32}
    (hU : 4294967296 ≤ una.val) (hU2 : una.val < seq.LIMIT.val)
    (hM : maxW.val < 1073741824)
    (hack : s_ack.toNat = sg_ack.val)
    (hlift : seq.lift_seq una sg_ack = ok ack) :
    ackAction true false (UInt32.ofNat una.val) (UInt32.ofNat una.val) maxW.val s_ack =
      if (ack.val < una.val - maxW.val ∨ ack.val > una.val) then .replyAck else .process := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hsz : UInt32.size = 4294967296 := rfl
  obtain ⟨l', hl', hlv⟩ := ok_of_spec (lift_seq_spec una sg_ack (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_ack.val < 4294967296 := by scalar_tac
  have huna_tn : (UInt32.ofNat una.val).toNat = una.val % 4294967296 := by simp
  have hlow_tn : (UInt32.ofNat una.val - UInt32.ofNat maxW.val).toNat =
      (una.val % 4294967296 + 4294967296 - maxW.val) % 4294967296 := by
    rw [UInt32.toNat_sub, huna_tn, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hsub1_tn : (s_ack - (UInt32.ofNat una.val - UInt32.ofNat maxW.val)).toNat =
      (sg_ack.val + 4294967296 - (una.val % 4294967296 + 4294967296 - maxW.val) % 4294967296) % 4294967296 := by
    rw [UInt32.toNat_sub, hack, hlow_tn]; omega
  have hsub2_tn : (UInt32.ofNat una.val - s_ack).toNat =
      (una.val % 4294967296 + 4294967296 - sg_ack.val) % 4294967296 := by
    rw [UInt32.toNat_sub, huna_tn, hack]; omega
  have hle_iff : (le32 (UInt32.ofNat una.val - UInt32.ofNat maxW.val) s_ack = true ∧
      le32 s_ack (UInt32.ofNat una.val) = true) ↔
      ¬ (ack.val < una.val - maxW.val ∨ ack.val > una.val) := by
    rw [le32_iff_sub_lt, le32_iff_sub_lt, hsub1_tn, hsub2_tn, hlv]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  unfold ackAction
  by_cases hbad : ack.val < una.val - maxW.val ∨ ack.val > una.val
  · simp only [hbad, ↓reduceIte]
    have hnot : ¬ (le32 (UInt32.ofNat una.val - UInt32.ofNat maxW.val) s_ack = true ∧
        le32 s_ack (UInt32.ofNat una.val) = true) := fun h => hle_iff.mp h hbad
    simp [hnot]
  · simp only [hbad, ↓reduceIte]
    have hok := hle_iff.mpr hbad
    simp [hok.1, hok.2]

/-! ## Section 2: Total Aeneas `*_spec` lemmas for non-reopen `TimeWait` arrivals -/

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem seq_sub0_spec (a b : U64) :
    ∃ r : U64, seq.sub0 a b = ok r ∧ r.val = a.val - b.val := by
  unfold seq.sub0
  refine ⟨core.num.U64.saturating_sub a b, rfl, ?_⟩
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have ha : a.bv.toNat < 2 ^ 64 := a.bv.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem conn_unsent_spec (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent iR iM eR eM c = ok u ∧
      u.val = c.send.buffer.len.val - (c.send.next.val - c.send.una.val) := by
  unfold conn.Conn.unsent
  obtain ⟨s1, hs1, hs1v⟩ := seq_sub0_spec c.send.next c.send.una
  obtain ⟨s2, hs2, hs2v⟩ := seq_sub0_spec (UScalar.cast .U64 c.send.buffer.len) s1
  have hcast : (UScalar.cast .U64 c.send.buffer.len).val = c.send.buffer.len.val := by
    rw [UScalar.cast_val_eq]
    have hlt : c.send.buffer.len.val < 2 ^ 64 := by
      have hb : c.send.buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send.buffer.len.hBounds
      have hs : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      omega
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt)
  refine ⟨s2, ?_, by omega⟩
  simp only [hs1, bind_ok, lift, hs2]

theorem ts_idle_limit_ms_spec :
    arrive.TS_IDLE_LIMIT_MS = ok 2073600000#u64 := by
  unfold arrive.TS_IDLE_LIMIT_MS
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.mul_spec (x := 24#u64) (y := 24#u64) (by rw [hmax]; decide))
  have ha_eq : a = 576#u64 := UScalar.eq_of_val_eq (by rw [hav]; decide)
  subst ha_eq
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.mul_spec (x := 576#u64) (y := 60#u64) (by rw [hmax]; decide))
  have hb_eq : b = 34560#u64 := UScalar.eq_of_val_eq (by rw [hbv]; decide)
  subst hb_eq
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.mul_spec (x := 34560#u64) (y := 60#u64) (by rw [hmax]; decide))
  have hc_eq : c = 2073600#u64 := UScalar.eq_of_val_eq (by rw [hcv]; decide)
  subst hc_eq
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.mul_spec (x := 2073600#u64) (y := 1000#u64) (by rw [hmax]; decide))
  have hd_eq : d = 2073600000#u64 := UScalar.eq_of_val_eq (by rw [hdv]; decide)
  subst hd_eq
  rw [ha, bind_ok, hb, bind_ok, hc, bind_ok, hd]

private theorem ingest_sack_loop_tw_spec (c : conn.Conn B E)
    (a : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (limit i : Usize)
    (hlim_le : limit.val ≤ 4) (hi_le : i.val ≤ limit.val)
    (huna_max : c.send.una = c.send.max) (huna_lim : c.send.una.val < seq.LIMIT.val) :
    arrive.Conn.ingest_sack_loop eR eM c a limit i = ok c := by
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have h4v : (4#usize).val = 4 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have husize_max : 4 ≤ UScalar.max UScalarTy.Usize := by
    rw [UScalar.max_def]; rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hstep : ∀ k (j : Usize), limit.val - j.val = k → j.val ≤ limit.val →
      arrive.Conn.ingest_sack_loop eR eM c a limit j = ok c := by
    intro k
    induction k with
    | zero =>
      intro j hk hle
      rw [arrive.Conn.ingest_sack_loop]
      have hnot : ¬ (j < limit) := by intro hlt; have : j.val < limit.val := hlt; omega
      simp [hnot]
    | succ k' ih =>
      intro j hk hle
      rw [arrive.Conn.ingest_sack_loop]
      have hlt : j < limit := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hj_lt : j.val < a.val.length := by have := a.property; omega
      have hblk : Array.index_usize a j = ok a.val[j.val] := by
        unfold Array.index_usize
        simp [List.getElem?_eq_getElem hj_lt]
      obtain ⟨left, hleft, _⟩ := ok_of_spec (lift_seq_spec c.send.una (a.val[j.val]).left (by omega))
      obtain ⟨right, hright, _⟩ := ok_of_spec (lift_seq_spec c.send.una (a.val[j.val]).right (by omega))
      have hcond : (((left > c.send.una) && (left < right)) && (right <= c.send.max)) = false := by
        rw [huna_max]
        by_cases h1 : left > c.send.max
        · by_cases h2 : left < right
          · have h3 : ¬ (right <= c.send.max) := by
              intro hle'; have : left.val > c.send.max.val := h1
              have : left.val < right.val := h2
              have : right.val ≤ c.send.max.val := hle'; omega
            simp [h1, h2, h3]
          · simp [h1, h2]
        · simp [h1]
      obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec
        (UScalar.add_spec (x := j) (y := 1#usize) (by omega))
      simp only [hblk, bind_ok, hleft, hright, hcond, Bool.false_eq_true, ↓reduceIte, hj1]
      exact ih j1 (by omega) (by omega)
  exact hstep (limit.val - i.val) i rfl hi_le

theorem ingest_sack_tw_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (huna_max : c.send.una = c.send.max) (huna_lim : c.send.una.val < seq.LIMIT.val) :
    ∃ cm : U8, arrive.Conn.ingest_sack iR iM eR eM c decoded = ok { c with cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with cold_mask := cm } := by
  unfold arrive.Conn.ingest_sack
  set count := UScalar.cast .Usize decoded.options.sack_len
  set limit := if count <= 4#usize then count else 4#usize
  have hlim_le : limit.val ≤ 4 := by
    dsimp only [limit]
    split
    · rename_i h; have : count.val ≤ (4#usize).val := h; exact this
    · rfl
  have hloop := ingest_sack_loop_tw_spec eR eM c decoded.options.sack limit 0#usize
    hlim_le (Nat.zero_le _) huna_max huna_lim
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c
  refine ⟨cm, ?_, hdef, hsound⟩
  simp only [lift, bind_ok]
  have hlim_eq : (if count <= 4#usize then ok count else ok 4#usize) = ok limit := by
    dsimp only [limit]; split <;> rfl
  rw [hlim_eq, bind_ok, hloop, bind_ok, hcm]

theorem note_rx_ack_window_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.note_rx_ack_window iR iM eR eM c seg =
      ok (if ((seg.flags &&& arrive.ACK) != 0#u8) then
            { c with has_rx_ack_window := true, last_rx_ack_window := seg.window }
          else c) := by
  unfold arrive.Conn.note_rx_ack_window
  rw [arrive_has_spec, bind_ok]
  split <;> rfl

theorem note_timestamp_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.note_timestamp iR iM eR eM c seg = ok c' ∧
      match seg.stamps with
      | none => c' = c
      | some (val, _) =>
        ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
          c' = if pos.val ≤ c.last_ack_sent.val then
                 { c with ts_recent := val, recv_cold := { c.recv_cold with ts_recent_at := c.now } }
               else c := by
  unfold arrive.Conn.note_timestamp
  cases hst : seg.stamps with
  | none => exact ⟨c, rfl, rfl⟩
  | some p =>
    rcases p with ⟨val, echo⟩
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    obtain ⟨pos, hpos, _⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    refine ⟨_, ?_, pos, hpos, rfl⟩
    simp only [uncurry_apply_pair, hpos, bind_ok]
    by_cases hle : pos <= c.last_ack_sent
    · have hlev : pos.val ≤ c.last_ack_sent.val := hle
      simp [hle, hlev]
    · have hlev : ¬ (pos.val ≤ c.last_ack_sent.val) := hle
      simp [hle, hlev]

theorem owe_challenge_ack_spec (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c' ∧
      ∃ (sent : Bool) (ch : conn.ChallengeLimit),
        c' = { c with ack_owed := if sent then true else c.ack_owed, challenge := ch } ∧
        ch.limit = c.challenge.limit ∧
        (c.challenge.count.val ≤ c.challenge.limit.val → ch.count.val ≤ ch.limit.val) := by
  unfold conn.Conn.owe_challenge_ack
  obtain ⟨diff, hdiff, _⟩ := seq_sub0_spec c.now c.challenge.window_ms
  simp only [hdiff, bind_ok]
  set i1 := if (c.challenge.count = 0#u32) || (diff >= 1000#u64) then c.now else c.challenge.window_ms
  set i2 := if (c.challenge.count = 0#u32) || (diff >= 1000#u64) then 0#u32 else c.challenge.count
  have hpair : (if (c.challenge.count = 0#u32) || (diff >= 1000#u64)
      then ok (c.now, 0#u32) else ok (c.challenge.window_ms, c.challenge.count)) = ok (i1, i2) := by
    dsimp only [i1, i2]; split <;> rfl
  rw [hpair, bind_ok]
  by_cases hlt : i2 < c.challenge.limit
  · have hltv : i2.val < c.challenge.limit.val := hlt
    have hmax : c.challenge.limit.val ≤ UScalar.max UScalarTy.U32 := by
      have hb : c.challenge.limit.val < 2 ^ UScalarTy.U32.numBits := c.challenge.limit.hBounds
      rw [UScalar.max_def]; simp [UScalarTy.numBits] at hb ⊢; omega
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
      (UScalar.add_spec (x := i2) (y := 1#u32) (by have h1 : (1#u32).val = 1 := rfl; omega))
    refine ⟨{ c with ack_owed := true, challenge := { c.challenge with window_ms := i1, count := i3 } },
      ?_, true, { c.challenge with window_ms := i1, count := i3 }, rfl, rfl, fun _ => by
        have h1 : (1#u32).val = 1 := rfl; dsimp only; omega⟩
    simp only [uncurry_apply_pair, hlt, ↓reduceIte, hi3, bind_ok]
  · refine ⟨{ c with challenge := { c.challenge with window_ms := i1, count := i2 } },
      ?_, false, { c.challenge with window_ms := i1, count := i2 }, rfl, rfl, fun hle => by
        have h0 : (0#u32).val = 0 := rfl
        dsimp only [i2]; split <;> omega⟩
    simp only [uncurry_apply_pair, hlt, ↓reduceIte]

theorem paws_rejects_fields_spec (c : conn.Conn B E) (flags : U8)
    (stamps : Option (U32 × U32)) :
    arrive.Conn.paws_rejects_fields iR iM eR eM c flags stamps =
      ok (if ((flags &&& arrive.RST) != 0#u8) then false
          else match c.agreed.stamps, stamps with
            | .On, some (v, _) =>
              TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val) &&
              decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
            | _, _ => false) := by
  unfold arrive.Conn.paws_rejects_fields
  rw [arrive_has_spec, bind_ok]
  cases hrst : ((flags &&& arrive.RST) != 0#u8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hst : c.agreed.stamps with
    | Off => simp
    | On =>
      simp only [bind_ok, ↓reduceIte]
      cases hss : stamps with
      | none => rfl
      | some p =>
        rcases p with ⟨v, echo⟩
        simp only [uncurry_apply_pair, seq_lt32_spec, bind_ok]
        cases hlt : TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val)
        · simp
        · simp only [↓reduceIte, Bool.true_and]
          obtain ⟨d, hd, hdv⟩ := seq_sub0_spec c.now c.recv_cold.ts_recent_at
          rw [hd, bind_ok, ts_idle_limit_ms_spec, bind_ok]
          congr 1
          have hlim : (2073600000#u64).val = TcpProtoSpec.tsIdleLimitMs := by decide
          by_cases hle : d <= 2073600000#u64
          · have hlev : d.val ≤ (2073600000#u64).val := hle
            rw [decide_eq_true hle, decide_eq_true (by omega)]
          · have hlev : ¬ (d.val ≤ (2073600000#u64).val) := hle
            rw [decide_eq_false hle, decide_eq_false (by omega)]
  · simp

theorem paws_rejects_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.paws_rejects iR iM eR eM c seg =
      ok (if ((seg.flags &&& arrive.RST) != 0#u8) then false
          else match c.agreed.stamps, seg.stamps with
            | .On, some (v, _) =>
              TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val) &&
              decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
            | _, _ => false) :=
  paws_rejects_fields_spec iR iM eR eM c seg.flags seg.stamps

theorem reset_tw_spec (c : conn.Conn B E) (hstate : c.state = conn.State.TimeWait) :
    ∃ cm : U8,
      let c1 : conn.Conn B E :=
        { c with
          state := conn.State.Closed,
          owes := resetOwes c.reset,
          ack_owed := false,
          changed := true,
          cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
          timers := conn.Timers.NONE,
          send := { c.send with
            fin := conn.Fin.None,
            buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
          recv := { c.recv with
            buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
            early := { c.recv.early with len := 0#usize } },
          sacked := { c.sacked with len := 0#usize },
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          keep_alive_owed := conn.KeepAlive.No,
          reopen := { c.reopen with tw_at_far := false },
          reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } }
      arrive.Conn.reset iR iM eR eM c = ok { c1 with cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      ColdMaskSound { c1 with cold_mask := cm } := by
  unfold arrive.Conn.reset
  have hst_eta : ∀ o, c.opened = o →
      ({ c with
        state := conn.State.TimeWait,
        opened := o,
        reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } } : conn.Conn B E) =
      { c with reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } } := by
    intro o ho; rw [← hstate, ← ho]
  set c1 : conn.Conn B E :=
    { c with
      state := conn.State.Closed,
      owes := resetOwes c.reset,
      ack_owed := false,
      changed := true,
      cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
      timers := conn.Timers.NONE,
      send := { c.send with
        fin := conn.Fin.None,
        buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
      recv := { c.recv with
        buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
        early := { c.recv.early with len := 0#usize } },
      sacked := { c.sacked with len := 0#usize },
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
      keep_alive_owed := conn.KeepAlive.No,
      reopen := { c.reopen with tw_at_far := false },
      reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } }
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c1
  have hdef0 : (cm.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef]
    dsimp only [c1]
    have hbv_val : ∀ u : U8, u.val = u.bv.toNat := fun _ => rfl
    have hbv : ((c.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) =
        (((c.cold_mask.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_DEFERRED.bv) : BitVec 8).toNat := by
      rw [hbv_val, hbv_val, ← BitVec.toNat_and]; rfl
    rw [hbv, BitVec.and_assoc]
    have hnot : (~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv : BitVec 8) = 0#8 := by
      unfold conn.COLD_DEFERRED; decide
    rw [hnot, BitVec.and_zero]; rfl
  refine ⟨cm, ?_, hdef0, hsound⟩
  rw [hstate]
  simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases ho : c.opened <;> (
    simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hst_eta _ ho, close_row_spec, bind_ok]
    simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok]
    have hcm' : conn.Conn.refresh_cold_mask iR iM eR eM c1 = ok { c1 with cold_mask := cm } := hcm
    have hc1_eq :
        ({ c with
          state := conn.State.Closed,
          owes := resetOwes c.reset,
          ack_owed := false,
          changed := true,
          cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
          timers := conn.Timers.NONE,
          send := { c.send with
            fin := conn.Fin.None,
            buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
          recv := { c.recv with
            buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
            early := { c.recv.early with len := 0#usize } },
          sacked := { c.sacked with len := 0#usize },
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          keep_alive_owed := conn.KeepAlive.No,
          reopen := { c.reopen with tw_at_far := false },
          reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } } : conn.Conn B E) = c1 := rfl
    rw [hc1_eq, hcm', bind_ok]; dsimp only [c1]; rw [ho])

theorem arrive_reset_tw_spec (c : conn.Conn B E) (sequence : U32)
    (hstate : c.state = conn.State.TimeWait) (hrx_lim : c.recv.next.val < seq.LIMIT.val) :
    ∃ pos : U64, seq.lift_seq c.recv.next sequence = ok pos ∧
      ∃ c' : conn.Conn B E, arrive.Conn.arrive_reset iR iM eR eM c sequence = ok c' ∧
        (pos = c.recv.next →
          ∃ cm : U8,
            c' = { c with
              state := conn.State.Closed,
              owes := resetOwes c.reset,
              ack_owed := false,
              changed := true,
              cold_mask := cm,
              timers := conn.Timers.NONE,
              send := { c.send with
                fin := conn.Fin.None,
                buffer := { c.send.buffer with start := 0#usize, len := 0#usize } },
              recv := { c.recv with
                buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
                early := { c.recv.early with len := 0#usize } },
              sacked := { c.sacked with len := 0#usize },
              keep_alive_at := seq.FAR,
              user_timeout_at := seq.FAR,
              keep_alive_owed := conn.KeepAlive.No,
              reopen := { c.reopen with tw_at_far := false },
              reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } } ∧
            (cm.val &&& conn.COLD_DEFERRED.val) = 0 ∧
            ColdMaskSound c') ∧
        (pos ≠ c.recv.next →
          ∃ (sent : Bool) (ch : conn.ChallengeLimit),
            c' = { c with ack_owed := if sent then true else c.ack_owed, challenge := ch } ∧
            ch.limit = c.challenge.limit ∧
            (c.challenge.count.val ≤ c.challenge.limit.val → ch.count.val ≤ ch.limit.val)) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨pos, hpos, _⟩ := ok_of_spec (lift_seq_spec c.recv.next sequence (by omega))
  by_cases heq : pos = c.recv.next
  · obtain ⟨cm, hrst, hdef0, hsound⟩ := reset_tw_spec iR iM eR eM c hstate
    refine ⟨pos, hpos, _, ?_, (fun _ => ⟨cm, rfl, hdef0, hsound⟩), (fun hne => absurd heq hne)⟩
    unfold arrive.Conn.arrive_reset
    rw [hpos, bind_ok]
    simp only [heq, ↓reduceIte, hrst]
  · obtain ⟨c', howe, sent, ch, hc', hlim_eq, hch_le⟩ := owe_challenge_ack_spec iR iM eR eM c
    refine ⟨pos, hpos, c', ?_, (fun h => absurd h heq), (fun _ => ⟨sent, ch, hc', hlim_eq, hch_le⟩)⟩
    unfold arrive.Conn.arrive_reset
    rw [hpos, bind_ok]
    simp only [heq, ↓reduceIte, howe]

theorem arrive_ack_tw_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (hstate : c.state = conn.State.TimeWait)
    (huna_lim : c.send.una.val < seq.LIMIT.val) (hsh : c.agreed.send_shift.val ≤ 14) :
    ∃ ack : U64, seq.lift_seq c.send.una seg.ack = ok ack ∧
      ∃ step c', arrive.Conn.arrive_ack iR iM eR eM c seg = ok (step, c') ∧
        let bad := ack.val < c.send.una.val - c.send.max_window.val ∨ ack.val > c.send.max.val
        (bad → step = arrive.Step.Drop ∧
          c' = { c with ack_owed := true, has_rx_ack_window := true, last_rx_ack_window := seg.window }) ∧
        (¬ bad → step = arrive.Step.Go ∧
          ∃ maxw' : U64,
            c' = { c with
              has_rx_ack_window := true,
              last_rx_ack_window := seg.window,
              send := { c.send with max_window := maxw' } } ∧
            maxw'.val = max (seg.window.val * 2 ^ c.agreed.send_shift.val) c.send.max_window.val) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨ack, hack, _⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack (by omega))
  obtain ⟨low, hlow, hlowv⟩ := seq_sub0_spec c.send.una c.send.max_window
  by_cases hbad : (ack < low) || (ack > c.send.max)
  · have hbadp : ack.val < c.send.una.val - c.send.max_window.val ∨ ack.val > c.send.max.val := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbad
      rcases hbad with h1 | h2
      · left; have : ack.val < low.val := h1; omega
      · right; exact h2
    refine ⟨ack, hack, arrive.Step.Drop,
      { c with ack_owed := true, has_rx_ack_window := true, last_rx_ack_window := seg.window },
      ?_, fun _ => ⟨rfl, rfl⟩, fun hnot => absurd hbadp hnot⟩
    unfold arrive.Conn.arrive_ack
    rw [hack, bind_ok, hstate]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hlow, hbad]
  · have hgoodp : ¬ (ack.val < c.send.una.val - c.send.max_window.val ∨ ack.val > c.send.max.val) := by
      intro h; apply hbad
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      rcases h with h1 | h2
      · left; change ack.val < low.val; omega
      · right; exact h2
    have hw_lt : seg.window.val < 65536 := by
      have hb := seg.window.hBounds; simp [UScalarTy.numBits] at hb; omega
    have hfrom_v : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
      unfold core.convert.num.FromU64U16.from
      simp only [UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨offered, hoff, hoffv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec (x := core.convert.num.FromU64U16.from seg.window)
        (y := c.agreed.send_shift) (UScalar.size .U64) (by simp [UScalarTy.numBits]; omega) rfl)
    have hoff_val : offered.val = seg.window.val * 2 ^ c.agreed.send_shift.val := by
      rw [hoffv, hfrom_v, Nat.shiftLeft_eq]
      have hpow : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hsh
      have hprod : seg.window.val * 2 ^ c.agreed.send_shift.val < 2 ^ 64 := by
        have : seg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hpow
        omega
      exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def, UScalarTy.numBits] using hprod)
    set maxw' := if offered > c.send.max_window then offered else c.send.max_window
    have hmaxw_eq : (if offered > c.send.max_window then ok offered else ok c.send.max_window) = ok maxw' := by
      dsimp only [maxw']; split <;> rfl
    have hmaxw_v : maxw'.val = max (seg.window.val * 2 ^ c.agreed.send_shift.val) c.send.max_window.val := by
      dsimp only [maxw']
      by_cases hgt : offered > c.send.max_window
      · have hgtv : offered.val > c.send.max_window.val := hgt
        simp only [hgt, ↓reduceIte]; omega
      · have hgtv : ¬ (offered.val > c.send.max_window.val) := hgt
        simp only [hgt, ↓reduceIte]; omega
    refine ⟨ack, hack, arrive.Step.Go,
      { c with
        has_rx_ack_window := true,
        last_rx_ack_window := seg.window,
        send := { c.send with max_window := maxw' } },
      ?_, fun h => absurd h hgoodp, fun _ => ⟨rfl, maxw', rfl, hmaxw_v⟩⟩
    unfold arrive.Conn.arrive_ack
    rw [hack, bind_ok, hstate]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hlow, hbad, lift]
    rw [hoff, bind_ok, hmaxw_eq, bind_ok]

theorem arrive_text_tw_spec (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = conn.State.TimeWait) (hrfin : c.recv.fin = true)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = true →
        ∃ tm : conn.Timers,
          c' = { c with
            state := conn.State.TimeWait, changed := true, ack_owed := true, timers := tm,
            keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
            reopen := { c.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
          tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
          tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
          tm.wake = tm.time_wait) ∧
      (((seg.flags &&& arrive.FIN) != 0#u8) = false → c' = c) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨pos, hpos, _⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
  have heta : { c with state := conn.State.TimeWait } = c := by rw [← hstate]
  have hnot_lim : ¬ (c.recv.next >= seq.LIMIT) := by
    intro h; have : c.recv.next.val ≥ seq.LIMIT.val := h; omega
  cases hfin : ((seg.flags &&& arrive.FIN) != 0#u8)
  · refine ⟨c, ?_, (fun h => by cases h), (fun _ => rfl)⟩
    unfold arrive.Conn.arrive_text
    rw [hstate]
    simp only [bind_ok, uncurry_apply_pair, hpos, arrive_has_spec, hfin, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, heta, hnot_lim]
  · obtain ⟨c', haf, hrf_t, _⟩ := arrive_fin_spec iR iM eR eM c hrx_lim
    obtain ⟨tm, hc', htm1, htm2, htm3, htm4, htm5, htm6⟩ := (hrf_t hrfin).1 hstate
    have hnot_lim' : ¬ (c'.recv.next >= seq.LIMIT) := by rw [hc']; exact hnot_lim
    refine ⟨c', ?_, (fun _ => ⟨tm, hc', htm1, htm2, htm3, htm4, htm5, htm6⟩), (fun h => by cases h)⟩
    unfold arrive.Conn.arrive_text
    rw [hstate]
    simp only [bind_ok, uncurry_apply_pair, hpos, arrive_has_spec, hfin, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte, heta, hrfin, Bool.true_or, haf, hnot_lim']

theorem arrive_open_eq_general_of_tw (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = conn.State.TimeWait) :
    arrive.Conn.arrive_open iR iM eR eM c seg bytes =
      arrive.Conn.arrive_open_general iR iM eR eM c seg bytes := by
  unfold arrive.Conn.arrive_open
  rw [hstate]
  simp only [bind_ok, uncurry_apply_pair, lift]
  have hwire : ∃ w : U32, seq.wire c.recv.next = ok w := by
    unfold seq.wire; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hwire
  rw [hw, bind_ok]
  have heta : ∀ (fi : conn.Fin) (id_ : conn.Idle), c.send.fin = fi → c.idle = id_ →
      ({ c with
        state := conn.State.TimeWait,
        idle := id_,
        send := { c.send with fin := fi } } : conn.Conn B E) = c := by
    intro fi id_ hfi hid_; rw [← hstate, ← hfi, ← hid_]
  cases hf : c.send.fin <;> cases hi : c.idle <;> (
    simp only [bind_ok, uncurry_apply_pair, Bool.false_and]
    rw [heta _ _ hf hi, paws_rejects_fields_spec, bind_ok]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte])

theorem segment_length_spec_tw (seg : arrive.Seg) (htext : seg.text.val ≤ 65535) :
    ∃ len : U64, arrive.segment_length seg = ok len ∧
      len.val = seg.text.val +
        (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0) := by
  unfold arrive.segment_length
  simp only [arrive_has_spec, bind_ok, lift]
  have hcast : (UScalar.cast .U64 seg.text).val = seg.text.val := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  set syn : U64 := if ((seg.flags &&& arrive.SYN) != 0#u8) then 1#u64 else 0#u64
  set fin : U64 := if ((seg.flags &&& arrive.FIN) != 0#u8) then 1#u64 else 0#u64
  have hsyn_eq : (if ((seg.flags &&& arrive.SYN) != 0#u8) then ok 1#u64 else ok 0#u64) = ok syn := by
    dsimp only [syn]; split <;> rfl
  have hfin_eq : (if ((seg.flags &&& arrive.FIN) != 0#u8) then ok 1#u64 else ok 0#u64) = ok fin := by
    dsimp only [fin]; split <;> rfl
  have hsyn_v : syn.val = if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0 := by
    dsimp only [syn]; split <;> rfl
  have hfin_v : fin.val = if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0 := by
    dsimp only [fin]; split <;> rfl
  have hsyn_le : syn.val ≤ 1 := by rw [hsyn_v]; split <;> omega
  have hfin_le : fin.val ≤ 1 := by rw [hfin_v]; split <;> omega
  obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 seg.text) (y := syn) (by omega))
  obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
    (UScalar.add_spec (x := s1) (y := fin) (by omega))
  refine ⟨s2, ?_, by omega⟩
  rw [hsyn_eq, bind_ok, hfin_eq, bind_ok, hs1, bind_ok, hs2]

/-- Total branch-by-branch spec for `arrive.Conn.arrive_open_general` in `TimeWait`
(`state = .TimeWait`, `recv.fin = true`, `send.fin = .Sent _`). -/
theorem arrive_open_general_tw_spec (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = conn.State.TimeWait) (hrfin : c.recv.fin = true)
    (hfin_sent : ∃ at', c.send.fin = conn.Fin.Sent at')
    (hB : 4294967296 ≤ c.recv.next.val) (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hW : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (huna_lim : c.send.una.val < seq.LIMIT.val) (hsh : c.agreed.send_shift.val ≤ 14)
    (htext : seg.text.val ≤ 65535) :
    let paws : Bool :=
      if ((seg.flags &&& arrive.RST) != 0#u8) then false
      else match c.agreed.stamps, seg.stamps with
        | .On, some (v, _) =>
          TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val) &&
          decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
        | _, _ => false
    let lenNat : Nat := seg.text.val +
      (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
      (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
    let acc : Bool := TcpLayerAcceptable.layerOk c.recv.next.val (c.recv.edge.val - c.recv.next.val)
      seg.seq.val lenNat
    let noteRx (x : conn.Conn B E) : conn.Conn B E :=
      if ((seg.flags &&& arrive.ACK) != 0#u8) then
        { x with has_rx_ack_window := true, last_rx_ack_window := seg.window }
      else x
    ∃ c', arrive.Conn.arrive_open_general iR iM eR eM c seg bytes = ok (arrive.Reply.None, c') ∧
      -- Case 1: PAWS or not acceptable
      ((paws = true ∨ acc = false) →
        (((seg.flags &&& arrive.RST) != 0#u8) = true → c' = noteRx c) ∧
        (((seg.flags &&& arrive.RST) != 0#u8) = false → paws = true →
          let nr := noteRx c
          c' = { nr with owes := true, ack_owed := true }) ∧
        (((seg.flags &&& arrive.RST) != 0#u8) = false → paws = false →
          let nr := noteRx c
          arrive.Conn.time_wait_again iR iM eR eM { nr with owes := true, ack_owed := true }
            seg.flags seg.seq seg.text = ok c')) ∧
      -- Case 2: acceptable & not PAWS
      (paws = false → acc = true →
        -- 2a: RST
        (((seg.flags &&& arrive.RST) != 0#u8) = true →
          ∃ c2, arrive.Conn.arrive_reset iR iM eR eM (noteRx c) seg.seq = ok c2 ∧
            c' = if c2.ack_owed then { c2 with owes := true } else c2) ∧
        -- 2b: non-RST
        (((seg.flags &&& arrive.RST) != 0#u8) = false →
          ∃ cTs,
            (match c.agreed.stamps with
              | .On => arrive.Conn.note_timestamp iR iM eR eM c seg = ok cTs
              | .Off => cTs = c) ∧
            -- 2b-i: SYN
            (((seg.flags &&& arrive.SYN) != 0#u8) = true →
              ∃ c3, conn.Conn.owe_challenge_ack iR iM eR eM (noteRx cTs) = ok c3 ∧
                c' = if c3.ack_owed then { c3 with owes := true } else c3) ∧
            -- 2b-ii: non-SYN, no ACK
            (((seg.flags &&& arrive.SYN) != 0#u8) = false →
              ((seg.flags &&& arrive.ACK) != 0#u8) = false →
              c' = cTs) ∧
            -- 2b-iii: non-SYN, ACK
            (((seg.flags &&& arrive.SYN) != 0#u8) = false →
              ((seg.flags &&& arrive.ACK) != 0#u8) = true →
              ∃ step c2, arrive.Conn.arrive_ack iR iM eR eM cTs seg = ok (step, c2) ∧
                (step = arrive.Step.Drop ∧
                  c' = { c2 with owes := if c2.ack_owed then true else c2.owes } ∨
                 step = arrive.Step.Go ∧
                  let c2e := { c2 with ecn :=
                    if (match c2.agreed.ecn with | .On => true | .Off => false) &&
                       ((seg.flags &&& arrive.CWR) != 0#u8)
                    then { c2.ecn with ece_owed := false } else c2.ecn }
                  ∃ c3, arrive.Conn.arrive_text iR iM eR eM c2e seg bytes = ok c3 ∧
                    c' = { c3 with owes := true })))) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨len, hlen, hlenv⟩ := segment_length_spec_tw seg htext
  have hlen_le : len.val ≤ 65537 := by
    rw [hlenv]
    have h1 : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
    have h2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
    omega
  obtain ⟨wnd, hwnd, hwndv⟩ : ∃ wnd : U64, conn.Conn.receive_window iR iM eR eM c = ok wnd ∧
      wnd.val = c.recv.edge.val - c.recv.next.val := by
    unfold conn.Conn.receive_window; exact seq_sub0_spec c.recv.edge c.recv.next
  have hacc_spec : arrive.acceptable c.recv.next wnd seg.seq len =
      ok (TcpLayerAcceptable.layerOk c.recv.next.val (c.recv.edge.val - c.recv.next.val)
        seg.seq.val (seg.text.val +
          (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
          (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0))) := by
    have hspec := TcpLayerAcceptable.acceptable_spec c.recv.next wnd seg.seq len
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨b, hb, hbv⟩ := ok_of_spec hspec
    rw [hb, hbv, hwndv, hlenv]
  set paws := if ((seg.flags &&& arrive.RST) != 0#u8) then false
      else match c.agreed.stamps, seg.stamps with
        | .On, some (v, _) =>
          TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.ts_recent.val) &&
          decide (c.now.val - c.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
        | _, _ => false
  set acc := TcpLayerAcceptable.layerOk c.recv.next.val (c.recv.edge.val - c.recv.next.val)
      seg.seq.val (seg.text.val +
        (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0))
  set noteRx : conn.Conn B E → conn.Conn B E := fun x =>
      if ((seg.flags &&& arrive.ACK) != 0#u8) then
        { x with has_rx_ack_window := true, last_rx_ack_window := seg.window }
      else x
  have hpaws_eq : arrive.Conn.paws_rejects iR iM eR eM c seg = ok paws :=
    paws_rejects_spec iR iM eR eM c seg
  have hacc_eq : arrive.acceptable c.recv.next wnd seg.seq len = ok acc := hacc_spec
  have hrej_branch : (paws = true ∨ acc = false) →
      ∃ c', arrive.Conn.arrive_open_general iR iM eR eM c seg bytes = ok (arrive.Reply.None, c') ∧
        (((seg.flags &&& arrive.RST) != 0#u8) = true → c' = noteRx c) ∧
        (((seg.flags &&& arrive.RST) != 0#u8) = false → paws = true →
          let nr := noteRx c; c' = { nr with owes := true, ack_owed := true }) ∧
        (((seg.flags &&& arrive.RST) != 0#u8) = false → paws = false →
          let nr := noteRx c
          arrive.Conn.time_wait_again iR iM eR eM { nr with owes := true, ack_owed := true }
            seg.flags seg.seq seg.text = ok c') := by
    intro hrej_or
    set nr := noteRx c
    have hnr_eq : arrive.Conn.note_rx_ack_window iR iM eR eM c seg = ok nr :=
      note_rx_ack_window_spec iR iM eR eM c seg
    cases hrst : ((seg.flags &&& arrive.RST) != 0#u8)
    · cases hp : paws
      · have hrx_nr : nr.recv.next.val < seq.LIMIT.val := by
          dsimp only [nr, noteRx]; split <;> exact hrx_lim
        obtain ⟨c2, htw, _⟩ := time_wait_again_spec iR iM eR eM
          { nr with owes := true, ack_owed := true } seg.flags seg.seq seg.text hrx_nr htext
        refine ⟨c2, ?_, (fun h => by cases h), (fun _ h => by cases h), (fun _ _ => htw)⟩
        unfold arrive.Conn.arrive_open_general
        rw [hlen, bind_ok, hpaws_eq, bind_ok, hwnd, bind_ok, hacc_eq, bind_ok]
        have hha : acc = false := by rcases hrej_or with h | h <;> simp_all
        simp only [hp, hha, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true,
          ↓reduceIte, hnr_eq, bind_ok, arrive_has_spec, hrst, htw]
      · refine ⟨{ nr with owes := true, ack_owed := true }, ?_,
          (fun h => by cases h), (fun _ _ => rfl), (fun _ h => by cases h)⟩
        unfold arrive.Conn.arrive_open_general
        rw [hlen, bind_ok, hpaws_eq, bind_ok, hwnd, bind_ok, hacc_eq, bind_ok]
        simp only [hp, Bool.true_or, ↓reduceIte, hnr_eq, bind_ok, arrive_has_spec, hrst,
          Bool.false_eq_true]
    · refine ⟨nr, ?_, (fun _ => rfl), (fun h => by cases h), (fun h => by cases h)⟩
      unfold arrive.Conn.arrive_open_general
      rw [hlen, bind_ok, hpaws_eq, bind_ok, hwnd, bind_ok, hacc_eq, bind_ok]
      cases hp : paws <;> cases ha : acc
      · simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true, ↓reduceIte,
          hnr_eq, bind_ok, arrive_has_spec, hrst]
      · exact False.elim (by rcases hrej_or with h | h <;> simp_all)
      · simp only [Bool.true_or, ↓reduceIte, hnr_eq, bind_ok, arrive_has_spec, hrst]
      · simp only [Bool.true_or, ↓reduceIte, hnr_eq, bind_ok, arrive_has_spec, hrst]
  by_cases hrej_or : paws = true ∨ acc = false
  · obtain ⟨c', hgen, h1, h2, h3⟩ := hrej_branch hrej_or
    refine ⟨c', hgen, (fun _ => ⟨h1, h2, h3⟩), fun hpf hat => False.elim ?_⟩
    rcases hrej_or with h | h
    · change paws = false at hpf; rw [hpf] at h; cases h
    · change acc = true at hat; rw [hat] at h; cases h
  · have hpf : paws = false := by
      cases hp : paws
      · rfl
      · exact False.elim (hrej_or (Or.inl hp))
    have hat : acc = true := by
      cases ha : acc
      · exact False.elim (hrej_or (Or.inr ha))
      · rfl
    by_cases hrst_b : ((seg.flags &&& arrive.RST) != 0#u8) = true
    · set nr := noteRx c
      have hnr_eq : arrive.Conn.note_rx_ack_window iR iM eR eM c seg = ok nr :=
        note_rx_ack_window_spec iR iM eR eM c seg
      have hnr_st : nr.state = conn.State.TimeWait := by
        dsimp only [nr, noteRx]; split <;> exact hstate
      have hnr_lim : nr.recv.next.val < seq.LIMIT.val := by
        dsimp only [nr, noteRx]; split <;> exact hrx_lim
      obtain ⟨_, _, c2, har, _, _⟩ := arrive_reset_tw_spec iR iM eR eM nr seg.seq hnr_st hnr_lim
      refine ⟨if c2.ack_owed then { c2 with owes := true } else c2, ?_,
        (fun h => absurd h hrej_or),
        (fun _ _ => ⟨(fun _ => ⟨c2, har, rfl⟩), (fun h => absurd (hrst_b.symm.trans h) (by decide))⟩)⟩
      unfold arrive.Conn.arrive_open_general
      rw [hlen, bind_ok, hpaws_eq, bind_ok, hwnd, bind_ok, hacc_eq, bind_ok]
      simp only [hpf, hat, not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, arrive_has_spec, hrst_b, bind_ok, hnr_eq, har]
      cases c2.ack_owed <;> rfl
    · have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := Bool.eq_false_iff.mpr hrst_b
      have hst_ts : ∃ cTs,
          (match c.agreed.stamps with
            | .On => arrive.Conn.note_timestamp iR iM eR eM c seg = ok cTs
            | .Off => cTs = c) ∧
          cTs.state = conn.State.TimeWait ∧
          cTs.recv.fin = true ∧
          cTs.recv.next = c.recv.next ∧
          cTs.send = c.send ∧
          cTs.agreed = c.agreed := by
        cases hst : c.agreed.stamps with
        | Off => exact ⟨c, rfl, hstate, hrfin, rfl, rfl, rfl⟩
        | On =>
          obtain ⟨cTs, hnt, hnt_eq⟩ := note_timestamp_spec iR iM eR eM c seg hrx_lim
          have hpres : cTs.state = conn.State.TimeWait ∧ cTs.recv.fin = true ∧
              cTs.recv.next = c.recv.next ∧ cTs.send = c.send ∧ cTs.agreed = c.agreed := by
            cases hss : seg.stamps with
            | none => rw [hss] at hnt_eq; rw [hnt_eq]; exact ⟨hstate, hrfin, rfl, rfl, rfl⟩
            | some p =>
              rcases p with ⟨v, e⟩; rw [hss] at hnt_eq
              obtain ⟨pos, _, hcTs⟩ := hnt_eq; rw [hcTs]
              split <;> exact ⟨hstate, hrfin, rfl, rfl, rfl⟩
          exact ⟨cTs, hnt, hpres⟩
      obtain ⟨cTs, hts_spec, hts_st, hts_rfin, hts_rnext, hts_send, hts_agreed⟩ := hst_ts
      by_cases hsyn_b : ((seg.flags &&& arrive.SYN) != 0#u8) = true
      · set nrTs := noteRx cTs
        have hnr_eq : arrive.Conn.note_rx_ack_window iR iM eR eM cTs seg = ok nrTs :=
          note_rx_ack_window_spec iR iM eR eM cTs seg
        have hnr_st : nrTs.state = conn.State.TimeWait := by
          dsimp only [nrTs, noteRx]; split <;> exact hts_st
        obtain ⟨c3, howe, _⟩ := owe_challenge_ack_spec iR iM eR eM nrTs
        refine ⟨if c3.ack_owed then { c3 with owes := true } else c3, ?_,
          (fun h => absurd h hrej_or),
          (fun _ _ => ⟨(fun h => absurd (hrst.symm.trans h) (by decide)), (fun _ => ⟨cTs, hts_spec,
            (fun _ => ⟨c3, howe, rfl⟩),
            (fun h => absurd (hsyn_b.symm.trans h) (by decide)),
            (fun h => absurd (hsyn_b.symm.trans h) (by decide))⟩)⟩)⟩
        unfold arrive.Conn.arrive_open_general
        rw [hlen, bind_ok, hpaws_eq, bind_ok, hwnd, bind_ok, hacc_eq, bind_ok]
        simp only [hpf, hat, not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, arrive_has_spec, hrst, bind_ok]
        cases hst : c.agreed.stamps <;> (
          rw [hst] at hts_spec
          have heta_ts : { c with agreed := { c.agreed with stamps := c.agreed.stamps } } = c := rfl
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          rw [← hst, heta_ts]
          first | (rw [hts_spec, bind_ok]) | (rw [← hts_spec])
          simp only [arrive_has_spec, hsyn_b, bind_ok, ↓reduceIte, hnr_eq]
          rw [hnr_st]
          cases ho : nrTs.opened <;> (
            simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have heta_nr :
                ({ nrTs with
                  state := conn.State.TimeWait,
                  opened := nrTs.opened } : conn.Conn B E) = nrTs := by rw [← hnr_st]
            rw [← ho, heta_nr, howe, bind_ok]
            cases c3.ack_owed <;> rfl))
      · have hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false := Bool.eq_false_iff.mpr hsyn_b
        by_cases hack_b : ((seg.flags &&& arrive.ACK) != 0#u8) = true
        · have huna_ts : cTs.send.una.val < seq.LIMIT.val := by rw [hts_send]; exact huna_lim
          have hsh_ts : cTs.agreed.send_shift.val ≤ 14 := by rw [hts_agreed]; exact hsh
          obtain ⟨ack, _, step, c2, haa, hbad, hgood⟩ :=
            arrive_ack_tw_spec iR iM eR eM cTs seg hts_st huna_ts hsh_ts
          by_cases hbad_p : ack.val < cTs.send.una.val - cTs.send.max_window.val ∨ ack.val > cTs.send.max.val
          · obtain ⟨rfl, hc2⟩ := hbad hbad_p
            set b6 := if c2.ack_owed then true else c2.owes
            have hb6 : (if c2.ack_owed then ok true else ok c2.owes) = ok b6 := by
              dsimp only [b6]; split <;> rfl
            refine ⟨{ c2 with owes := b6 }, ?_, (fun h => absurd h hrej_or),
              (fun _ _ => ⟨(fun h => absurd (hrst.symm.trans h) (by decide)), (fun _ => ⟨cTs, hts_spec,
                (fun h => absurd (hsyn.symm.trans h) (by decide)),
                (fun _ h => absurd (hack_b.symm.trans h) (by decide)),
                (fun _ _ => ⟨.Drop, c2, haa, Or.inl ⟨rfl, rfl⟩⟩)⟩)⟩)⟩
            unfold arrive.Conn.arrive_open_general
            rw [hlen, bind_ok, hpaws_eq, bind_ok, hwnd, bind_ok, hacc_eq, bind_ok]
            simp only [hpf, hat, not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, arrive_has_spec, hrst, bind_ok]
            cases hst : c.agreed.stamps <;> (
              rw [hst] at hts_spec
              have heta_ts : { c with agreed := { c.agreed with stamps := c.agreed.stamps } } = c := rfl
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
              rw [← hst, heta_ts]
              first | (rw [hts_spec, bind_ok]) | (rw [← hts_spec])
              simp only [arrive_has_spec, hsyn, hack_b, bind_ok, Bool.false_eq_true, ↓reduceIte,
                haa, uncurry_apply_pair, hb6])
          · obtain ⟨rfl, maxw', hc2, _⟩ := hgood hbad_p
            have hc2_st : c2.state = conn.State.TimeWait := by rw [hc2]; exact hts_st
            have hc2_rfin : c2.recv.fin = true := by rw [hc2]; exact hts_rfin
            have hc2_rnext : c2.recv.next.val < seq.LIMIT.val := by rw [hc2, hts_rnext]; exact hrx_lim
            have hc2_fsent : ∃ at', c2.send.fin = conn.Fin.Sent at' := by
              rw [hc2]; dsimp only; rw [hts_send]; exact hfin_sent
            set c2e : conn.Conn B E :=
              { c2 with ecn :=
                if (match c2.agreed.ecn with | .On => true | .Off => false) &&
                   ((seg.flags &&& arrive.CWR) != 0#u8)
                then { c2.ecn with ece_owed := false } else c2.ecn }
            obtain ⟨c3, hatxt, hfin_t, hfin_f⟩ := arrive_text_tw_spec iR iM eR eM c2e seg bytes
              hc2_st hc2_rfin hc2_rnext
            have hc3_st : c3.state = conn.State.TimeWait := by
              cases hff : ((seg.flags &&& arrive.FIN) != 0#u8)
              · rw [hfin_f hff]; exact hc2_st
              · obtain ⟨tm, hc3_eq, _⟩ := hfin_t hff; rw [hc3_eq]
            have hc3_fsent : ∃ at', c3.send.fin = conn.Fin.Sent at' := by
              cases hff : ((seg.flags &&& arrive.FIN) != 0#u8)
              · rw [hfin_f hff]; exact hc2_fsent
              · obtain ⟨tm, hc3_eq, _⟩ := hfin_t hff; rw [hc3_eq]; exact hc2_fsent
            obtain ⟨at', hat'⟩ := hc3_fsent
            obtain ⟨u, hu, _⟩ := conn_unsent_spec iR iM eR eM c3
            refine ⟨{ c3 with owes := true }, ?_, (fun h => absurd h hrej_or),
              (fun _ _ => ⟨(fun h => absurd (hrst.symm.trans h) (by decide)), (fun _ => ⟨cTs, hts_spec,
                (fun h => absurd (hsyn.symm.trans h) (by decide)),
                (fun _ h => absurd (hack_b.symm.trans h) (by decide)),
                (fun _ _ => ⟨.Go, c2, haa, Or.inr ⟨rfl, c3, hatxt, rfl⟩⟩)⟩)⟩)⟩
            unfold arrive.Conn.arrive_open_general
            rw [hlen, bind_ok, hpaws_eq, bind_ok, hwnd, bind_ok, hacc_eq, bind_ok]
            simp only [hpf, hat, not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, arrive_has_spec, hrst, bind_ok]
            cases hst : c.agreed.stamps <;> (
              rw [hst] at hts_spec
              have heta_ts : { c with agreed := { c.agreed with stamps := c.agreed.stamps } } = c := rfl
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
              rw [← hst, heta_ts]
              first | (rw [hts_spec, bind_ok]) | (rw [← hts_spec])
              simp only [arrive_has_spec, hsyn, hack_b, bind_ok, Bool.false_eq_true, ↓reduceIte,
                haa, uncurry_apply_pair]
              cases he : c2.agreed.ecn <;> (
                have heta_e : ∀ es, ({ c2 with agreed := { c2.agreed with ecn := c2.agreed.ecn }, ecn := es } : conn.Conn B E) =
                    { c2 with ecn := es } := fun _ => rfl
                have heta_e0 : ({ c2 with agreed := { c2.agreed with ecn := c2.agreed.ecn } } : conn.Conn B E) = c2 := rfl
                simp only [bind_ok, uncurry_apply_pair, arrive_has_spec]
                cases hcwr : ((seg.flags &&& arrive.CWR) != 0#u8) <;> (
                  simp only [Bool.and_false, Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
                  rw [← he]
                  try rw [heta_e]
                  try rw [heta_e0]
                  have htxt' := hatxt
                  simp only [c2e, he, hcwr, Bool.and_false, Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htxt'
                  rw [htxt', bind_ok, hc3_st]
                  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                  have heta3 : { c3 with state := conn.State.TimeWait } = c3 := by rw [← hc3_st]
                  rw [heta3, hu, bind_ok, hat']
                  cases hres : c3.resend <;> cases hka : c3.keep_alive_owed <;> (
                    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true,
                      decide_true, Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte]
                    congr 2; rw [← hc3_st, ← hres, ← hka, ← hat']))))
        · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := Bool.eq_false_iff.mpr hack_b
          refine ⟨cTs, ?_, (fun h => absurd h hrej_or),
            (fun _ _ => ⟨(fun h => absurd (hrst.symm.trans h) (by decide)), (fun _ => ⟨cTs, hts_spec,
              (fun h => absurd (hsyn.symm.trans h) (by decide)),
              (fun _ _ => rfl),
              (fun _ h => absurd (hack.symm.trans h) (by decide))⟩)⟩)⟩
          unfold arrive.Conn.arrive_open_general
          rw [hlen, bind_ok, hpaws_eq, bind_ok, hwnd, bind_ok, hacc_eq, bind_ok]
          simp only [hpf, hat, not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, arrive_has_spec, hrst, bind_ok]
          cases hst : c.agreed.stamps <;> (
            rw [hst] at hts_spec
            have heta_ts : { c with agreed := { c.agreed with stamps := c.agreed.stamps } } = c := rfl
            simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
            rw [← hst, heta_ts]
            first | (rw [hts_spec, bind_ok]) | (rw [← hts_spec])
            simp only [arrive_has_spec, hsyn, hack, bind_ok, Bool.false_eq_true, ↓reduceIte])

/-- Total spec for `arrive.Conn.arrive_open_with` on a non-reopen `TimeWait` row
(`canReopenTw c seg = false`). -/
theorem arrive_open_with_tw_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hstate : c.state = conn.State.TimeWait) (hno_reopen : canReopenTw c seg = false)
    (huna_max : c.send.una = c.send.max) (huna_lim : c.send.una.val < seq.LIMIT.val) :
    ∃ cm1 : U8,
      let c1 := if (match c.agreed.sack with | .On => true | .Off => false) &&
          (decoded.options.sack_len > 0#u8) && ((seg.flags &&& arrive.ACK) != 0#u8)
        then { c with cold_mask := cm1 } else c
      (cm1.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with cold_mask := cm1 } ∧
      ∀ c2, arrive.Conn.arrive_open_general iR iM eR eM c1 seg bytes = ok (arrive.Reply.None, c2) →
        ∃ c3, arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
          ok (arrive.Reply.None, c3) ∧
          (ce = true ∧ c2.agreed.ecn = conn.Ecn.On ∧ ((seg.flags &&& arrive.RST) != 0#u8) = false →
            ∃ cm3 : U8,
              c3 = { c2 with cold_mask := cm3, ecn := { c2.ecn with ece_owed := true } } ∧
              (cm3.val &&& conn.COLD_DEFERRED.val) = (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
              ColdMaskSound c3) ∧
          (¬ (ce = true ∧ c2.agreed.ecn = conn.Ecn.On ∧ ((seg.flags &&& arrive.RST) != 0#u8) = false) →
            c3 = c2) := by
  obtain ⟨cm1, hing, hdef1, hsound1⟩ := ingest_sack_tw_spec iR iM eR eM c decoded huna_max huna_lim
  refine ⟨cm1, hdef1, hsound1, fun c2 hgen => ?_⟩
  set c1 : conn.Conn B E :=
    if (match c.agreed.sack with | .On => true | .Off => false) &&
        (decoded.options.sack_len > 0#u8) && ((seg.flags &&& arrive.ACK) != 0#u8)
      then { c with cold_mask := cm1 } else c
  have hc1_st : c1.state = conn.State.TimeWait := by
    dsimp only [c1]
    by_cases hcond : ((match c.agreed.sack with | .On => true | .Off => false) &&
        (decoded.options.sack_len > 0#u8) && ((seg.flags &&& arrive.ACK) != 0#u8)) = true
    · simp only [hcond, ↓reduceIte]; exact hstate
    · simp only [hcond, ↓reduceIte]; exact hstate
  have hprefix : arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      (do
        let (e, b2) ← match c2.agreed.ecn with
          | conn.Ecn.Off => ok (conn.Ecn.Off, false)
          | conn.Ecn.On => ok (conn.Ecn.On, true)
        if (ce && b2) && (¬ ((seg.flags &&& arrive.RST) != 0#u8)) then
          let self3 ← conn.Conn.refresh_cold_mask iR iM eR eM
            { c2 with agreed := { c2.agreed with ecn := e }, ecn := { c2.ecn with ece_owed := true } }
          ok (arrive.Reply.None, self3)
        else ok (arrive.Reply.None, { c2 with agreed := { c2.agreed with ecn := e } })) := by
    unfold arrive.Conn.arrive_open_with
    rw [can_reopen_time_wait_spec, hno_reopen, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, arrive_has_spec, bind_ok]
    cases hs : c.agreed.sack with
    | Off =>
      have heta : { c with agreed := { c.agreed with sack := conn.Sack.Off } } = c := by rw [← hs]
      have hc1_eq : c1 = c := by simp [c1, hs]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, heta]
      rw [← hc1_eq, arrive_open_eq_general_of_tw iR iM eR eM c1 seg bytes hc1_st, hgen, bind_ok]
      rfl
    | On =>
      have heta : { c with agreed := { c.agreed with sack := conn.Sack.On } } = c := by rw [← hs]
      simp only [bind_ok, uncurry_apply_pair, Bool.true_and, heta]
      cases hgt : decide (decoded.options.sack_len > 0#u8) <;>
        cases hack : ((seg.flags &&& arrive.ACK) != 0#u8)
      · have hc1_eq : c1 = c := by
          simp only [c1, hs, hgt, hack, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [← hc1_eq, arrive_open_eq_general_of_tw iR iM eR eM c1 seg bytes hc1_st, hgen, bind_ok]
        rfl
      · have hc1_eq : c1 = c := by
          simp only [c1, hs, hgt, hack, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [← hc1_eq, arrive_open_eq_general_of_tw iR iM eR eM c1 seg bytes hc1_st, hgen, bind_ok]
        rfl
      · have hc1_eq : c1 = c := by
          simp only [c1, hs, hgt, hack, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [← hc1_eq, arrive_open_eq_general_of_tw iR iM eR eM c1 seg bytes hc1_st, hgen, bind_ok]
        rfl
      · have hc1_eq : c1 = { c with cold_mask := cm1 } := by
          simp only [c1, hs, hgt, hack, Bool.true_and, Bool.and_true, ↓reduceIte]
        simp only [Bool.and_true, ↓reduceIte, hing, bind_ok]
        rw [← hc1_eq, arrive_open_eq_general_of_tw iR iM eR eM c1 seg bytes hc1_st, hgen, bind_ok]
        rfl
  cases he : c2.agreed.ecn with
  | Off =>
    have heta : { c2 with agreed := { c2.agreed with ecn := conn.Ecn.Off } } = c2 := by rw [← he]
    refine ⟨c2, ?_, (fun h => by cases h.2.1), (fun _ => rfl)⟩
    rw [hprefix, he]; simp [heta]
  | On =>
    have heta : { c2 with agreed := { c2.agreed with ecn := conn.Ecn.On } } = c2 := by rw [← he]
    by_cases hce_b : ce = true
    · by_cases hrst_b : ((seg.flags &&& arrive.RST) != 0#u8) = true
      · refine ⟨c2, ?_, (fun h => absurd (hrst_b.symm.trans h.2.2) (by decide)), (fun _ => rfl)⟩
        rw [hprefix, he]; simp [hce_b, hrst_b, heta]
      · have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := Bool.eq_false_iff.mpr hrst_b
        obtain ⟨cm3, hcm3, hdef3, hsound3⟩ :=
          refresh_cold_mask_spec iR iM eR eM { c2 with ecn := { c2.ecn with ece_owed := true } }
        refine ⟨{ c2 with cold_mask := cm3, ecn := { c2.ecn with ece_owed := true } },
          ?_, (fun _ => ⟨cm3, rfl, hdef3, hsound3⟩), (fun h => absurd ⟨hce_b, rfl, hrst⟩ h)⟩
        rw [hprefix, he]
        simp only [bind_ok, uncurry_apply_pair, hce_b, hrst, Bool.and_true, Bool.false_eq_true,
          not_false_eq_true, decide_true, ↓reduceIte]
        have heta' :
            ({ c2 with
              agreed := { c2.agreed with ecn := conn.Ecn.On },
              ecn := { c2.ecn with ece_owed := true } } : conn.Conn B E) =
            { c2 with ecn := { c2.ecn with ece_owed := true } } := by rw [← he]
        rw [heta', hcm3, bind_ok]
    · have hce : ce = false := Bool.eq_false_iff.mpr hce_b
      refine ⟨c2, ?_, (fun h => absurd (hce.symm.trans h.1) (by decide)), (fun _ => rfl)⟩
      rw [hprefix, he]; simp [hce, heta]

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveTwSpec.peerFinSeq_eq_next_sub_one
#print axioms TcpLayerTopCloseArriveTwSpec.arrive_open_general_tw_spec
#print axioms TcpLayerTopCloseArriveTwSpec.arrive_open_with_tw_spec

end TcpLayerTopCloseArriveTwSpec
