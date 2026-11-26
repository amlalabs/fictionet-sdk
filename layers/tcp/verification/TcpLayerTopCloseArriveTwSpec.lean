import TcpLayerTopCloseArriveTwRfc
import TcpLayerTopCloseArriveCommon
import TcpLayerTopDataGeneralEnvTraceSyn
import TcpLayerTopCloseArriveSyncSpec

/-! # Phase 3 (close): pure RFC helpers and total Aeneas `*_spec` lemmas for non-reopen `TIME-WAIT` arrivals

1. Pure RFC helpers:
   * `receiveState_isSome_iff_peerSyn_of_valid`: under `ValidTraceUntimed`,
     `(receiveState a p).isSome = (peerSyn p).isSome`.
   * `peerFinSeq_eq_next_sub_one`: once `rs.finDone = true`, `peerFinSeq a p = some (rs.next - 1)`.
   * `acceptable_false_of_finSeq_eq_prev`: a FIN with `finSeqOf seg = rcvNxt - 1` is never acceptable.
   * `finSeqOf_eq_prev_iff_lifted`: connects `time_wait_again`'s `lifted + text + 1 = recv.next`
     with `finSeqOf seg = UInt32.ofNat recv.next.val - 1`.
   * `lift_seq_le_lastAckSent_iff_le32`: aligns Rust's `lift_seq recv.next seg.seq ≤ last_ack_sent`
     with `TcpProtoSpec.le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat last_ack_sent.val)` on
     acceptable segments.
   * `ackAction_tw_iff`: aligns `arrive_ack`'s `ack < low || ack > max` check in `TimeWait`
     (`una = max`) with `TcpProtoSpec.ackAction true false`.
2. Total Aeneas `*_spec` lemmas for non-reopen `TimeWait` arrivals:
   * `owe_challenge_ack_spec`, `paws_rejects_fields_spec`, `paws_rejects_spec`,
     `arrive_text_tw_spec`. The arrival itself runs through
     `TcpLayerTopCloseArriveSyncSpec` (`arrive_open_with_reduce_spec`,
     `arrive_open_general_with_sync_spec`, `arrive_reset_sync_spec`, `note_timestamp_spec`).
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
        | closeRequested _ => simp [receiveStep]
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
      | closeRequested _ => simp [receiveStep]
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
    | closeRequested _ => exact hinv_pre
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
            intro h0; subst h0; simp at hyf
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

theorem owe_challenge_ack_spec (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c' ∧
      ∃ (sent : Bool) (ch : conn.ChallengeLimit),
        c' = { c with ack_owed := if sent then true else c.ack_owed, challenge := ch } ∧
        ch.limit = c.challenge.limit ∧
        (c.challenge.count.val ≤ c.challenge.limit.val → ch.count.val ≤ ch.limit.val) := by
  obtain ⟨c', h, sent, ch, hc, hl, _, hle⟩ :=
    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
  exact ⟨c', h, sent, ch, hc, hl, hle⟩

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
  obtain ⟨c', h, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_text_no_data_spec iR iM eR eM
    c seg bytes (Or.inr (Or.inr (Or.inr hstate))) hrfin hrx_lim
  exact ⟨c', h, fun hfin => (hon hfin).1 hstate, hoff⟩

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveTwSpec.peerFinSeq_eq_next_sub_one
#print axioms TcpLayerTopCloseArriveTwSpec.arrive_text_tw_spec

end TcpLayerTopCloseArriveTwSpec
