import TcpSerialEquivalence
import Aeneas

/-! Pure receive-state facts on valid TCP event traces. The existing namespace
keeps the public helper names available to TIME-WAIT callers. -/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwSpec

private theorem lt32_iff_sub_pos_lt (a b : UInt32) :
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
    (rs.finDone = false → ∀ f, rs.fin = some f → le32 rs.next f = true) ∧
    (rs.finDone = true → rs.queued = [])

private theorem no_position_after_next_before_fin (n y : UInt32)
    (after : le32 n y = true) (before : le32 y (n - 1) = true) : False := by
  rw [le32_iff_sub_lt] at after before
  have hn : n.toNat < 4294967296 := n.toNat_lt
  have hy : y.toNat < 4294967296 := y.toNat_lt
  have one : (1 : UInt32).toNat = 1 := rfl
  rw [UInt32.toNat_sub] at after
  rw [UInt32.toNat_sub, UInt32.toNat_sub, one] at before
  omega

private theorem retain_finInv (q : ReceiveState) (kept : List UInt32)
    (inv : RcvFinInv (some q)) (subset : ∀ y ∈ kept, y ∈ q.queued) :
    RcvFinInv (some { q with queued := kept, fin := q.fin.filter (fun f => q.finDone || kept.contains f) }) := by
  refine ⟨?_, ?_, ?_⟩
  · intro done
    change q.finDone = true at done
    simp [done, inv.1 done]
  · intro notDone f fin
    simp only [Option.filter_eq_some_iff] at fin
    exact inv.2.1 notDone f fin.1
  · intro done
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y member
    have old := subset y member
    rw [inv.2.2 done] at old
    cases old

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

private theorem receiveFinInv_of_discard (oldFin : Option UInt32)
    (q : ReceiveState) (queue : List UInt32) (discard : Bool)
    (h : RcvFinInv (some q)) (hdiscard : discard = true → q.finDone = false) :
    RcvFinInv (some { q with
      queued := if discard then queue else q.queued
      fin := if discard then oldFin.filter (le32 q.next) else q.fin }) := by
  cases discard
  · exact h
  · have hdone := hdiscard rfl
    cases oldFin with
    | none => simp [RcvFinInv, hdone]
    | some f =>
      cases hafter : le32 q.next f <;> simp [RcvFinInv, hdone, hafter]

private theorem receiveArrival_finInv_core (a : Agreed) (pre : List Event) (r : Rx)
    (st : Option ReceiveState) (hinv : RcvFinInv st)
    (htk : r.taken = true)
    (hadded_le : ∀ y ∈ receivePositions a pre r,
      le32 (st.getD { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }).next y = true) :
    RcvFinInv (receiveArrival a pre st r) := by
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
          · exact hold_inv.2.1 hdone f0 hof
      · exact hold_inv.2.1 hdone f hf
    suffices ∀ (fin0 : Option UInt32), (∀ f, fin0 = some f → le32 old.next f = true) →
        let qs := (old.queued ++ receivePositions a pre r).filter fun y =>
          le32 old.next y && (match fin0 with | none => true | some f => le32 y f)
        let n := if (established a (pre ++ [.received r]) ||
            ((peerSyn pre).isSome && (ourFinSeq pre).isSome)) then
          consumePositions qs.length old.next qs else old.next
        let q : ReceiveState :=
          { next := n, queued := qs.filter (fun y => le32 n y), fin := fin0,
            finDone := fin0.any (fun f => lt32 f n) }
        RcvFinInv (some q) by
      refine receiveFinInv_of_discard old.fin _ _ _ (this fin hfin_le) ?_
      intro h
      have hnot := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
      exact Bool.eq_false_iff.mpr (Bool.not_eq.mp hnot)
    intro fin0 hfin0_le
    cases fin0 with
    | none =>
      exact ⟨(fun h => by cases h), (fun _ _ hf => by cases hf), (fun h => by cases h)⟩
    | some f =>
      have hle_nf : le32 old.next f = true := hfin0_le f rfl
      set qs := (old.queued ++ receivePositions a pre r).filter fun y => le32 old.next y && le32 y f
      have hqs_le : ∀ y ∈ qs, le32 y f = true := by
        intro y hy
        dsimp only [qs] at hy
        rw [List.mem_filter] at hy
        exact (Bool.and_eq_true _ _ |>.mp hy.2).2
      set n := if (established a (pre ++ [.received r]) ||
          ((peerSyn pre).isSome && (ourFinSeq pre).isSome)) then
        consumePositions qs.length old.next qs else old.next
      have hn_inv : (lt32 f n = true → f = n - 1) ∧ (lt32 f n = false → le32 n f = true) := by
        dsimp only [n]
        split
        · exact consumePositions_fin_inv qs f hqs_le qs.length old.next hle_nf
        · exact consumePositions_fin_inv qs f hqs_le 0 old.next hle_nf
      dsimp only [RcvFinInv, Option.any_some]
      refine ⟨fun hlt => ?_, fun hnl f' hf' => ?_, fun hlt => ?_⟩
      · exact congrArg some (hn_inv.1 hlt)
      · obtain rfl := Option.some.inj hf'
        exact hn_inv.2 hnl
      · apply List.eq_nil_iff_forall_not_mem.mpr
        intro y member
        obtain ⟨inQueue, after⟩ := List.mem_filter.mp member
        have before := hqs_le y inQueue
        rw [hn_inv.1 hlt] at before
        exact no_position_after_next_before_fin n y after before
  · simp only [↓reduceIte, Option.map_some, RcvFinInv]
    exact hold_inv

/-- The positions an arrival offers are at or past the receive state's RCV.NXT
(`RcvNxtOk` once the peer's SYN is in; the SYN's own positions before). -/
private theorem receivePositions_le_old {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} {pre : List Event} {r : Rx}
    (hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net (cfgOf secret) a pe)
    (hev_last : EventOk net (cfgOf secret) a (pre, .received r)) :
    ∀ y ∈ receivePositions a pre r,
      le32 ((receiveState a pre).getD
        { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }).next y = true := by
  have hisSome_pre := receiveState_isSome_iff_peerSyn_of_valid hpre_evs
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
        exact ⟨hinv_pre.1, hinv_pre.2.1, fun done => by
          simp only [hinv_pre.2.2 done, List.filter_nil]⟩
    | closed _ _ => exact hinv_pre
    | cwndReduced _ => exact hinv_pre
    | pathMtuReduced _ _ => exact hinv_pre
    | pathMtuConfirmed _ _ => exact hinv_pre
    | pathProbeRequested _ _ _ => exact hinv_pre
    | closeRequested _ => exact hinv_pre
    | received r =>
      dsimp only [receiveStep]
      suffices raw : RcvFinInv (receiveArrival a pre (receiveState a pre) r) by
        have queue := hev_last.2.2.2.2.2.2.2.2.2.2.2.1
        change ReceiveQueueOk a pre r at queue
        unfold ReceiveQueueOk at queue
        cases arrival : receiveArrival a pre (receiveState a pre) r with
        | none => trivial
        | some q =>
          rw [arrival] at raw queue
          exact retain_finInv q r.d.queued raw queue
      cases htk : r.taken
      · unfold receiveArrival
        simp only [htk, Bool.not_false, ↓reduceIte]
        cases hrs : receiveState a pre with
        | none => trivial
        | some rs =>
          rw [hrs] at hinv_pre
          exact hinv_pre
      · exact receiveArrival_finInv_core a pre r (receiveState a pre) hinv_pre htk
          (receivePositions_le_old hpre_evs hev_last)

private theorem lt32_false_of_le32 {n f : UInt32} (h : le32 n f = true) : lt32 f n = false := by
  cases hlt : lt32 f n
  · rfl
  · exfalso
    have h1 := (le32_iff_sub_lt n f).mp h
    have h2 := (lt32_iff_sub_pos_lt f n).mp hlt
    have hf : f.toNat < 4294967296 := f.toNat_lt
    have hn : n.toNat < 4294967296 := n.toNat_lt
    rw [UInt32.toNat_sub] at h1 h2
    omega

/-- **An arrival that may not move RCV.NXT consumes no FIN** (RFC 9293
section 3.10.7.2, LISTEN: "any other control or text should be queued for
processing later"; `receiveArrival` advances RCV.NXT only once `established`,
or in FIN-WAIT-1 entered by a CLOSE in SYN-RECEIVED, section 3.10.7.4): on a
valid trace, when the receive state before has not consumed the peer's FIN,
the log with the arrival is not established and the arrival does not find the
peer's SYN processed with our FIN sent, the arrival leaves the FIN
unconsumed. -/
theorem receiveArrival_finDone_false {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} {pre : List Event} {r : Rx}
    (hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net (cfgOf secret) a pe)
    (hev_last : EventOk net (cfgOf secret) a (pre, .received r))
    (hready : (established a (pre ++ [.received r]) ||
      ((peerSyn pre).isSome && (ourFinSeq pre).isSome)) = false)
    (hold : ∀ rs, receiveState a pre = some rs → rs.finDone = false) :
    ∀ q, receiveArrival a pre (receiveState a pre) r = some q → q.finDone = false := by
  have hinv := receiveState_finInv_of_valid hpre_evs
  have hle := receivePositions_le_old hpre_evs hev_last
  intro q
  unfold receiveArrival
  cases htk : r.taken
  · simp only [htk, Bool.not_false, ↓reduceIte]
    exact hold q
  · simp only [htk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hold_inv : RcvFinInv (some ((receiveState a pre).getD
        { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false })) := by
      cases hrs : receiveState a pre with
      | none => simp [RcvFinInv]
      | some rs => rw [hrs] at hinv; exact hinv
    have hdone : ((receiveState a pre).getD
        { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }).finDone =
        false := by
      cases hrs : receiveState a pre with
      | none => rfl
      | some rs => exact hold rs hrs
    set old := (receiveState a pre).getD
      { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }
    simp only [hdone, Bool.false_eq_true, ↓reduceIte, hready]
    intro hq
    rw [← Option.some.inj hq]
    have key : ∀ fin0 : Option UInt32, (∀ f, fin0 = some f → le32 old.next f = true) →
        fin0.any (fun f => lt32 f old.next) = false := by
      intro fin0 h0
      cases fin0 with
      | none => rfl
      | some f => exact lt32_false_of_le32 (h0 f rfl)
    apply key
    intro f hf
    split at hf
    · rename_i hcond
      have hmem : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) ∈ receivePositions a pre r := by
        have hc2 := (Bool.and_eq_true _ _ |>.mp hcond).2
        exact List.contains_iff_mem.mp hc2
      cases hof : old.fin with
      | none =>
        rw [hof] at hf; obtain rfl := Option.some.inj hf
        exact hle _ hmem
      | some f0 =>
        rw [hof] at hf; obtain rfl := Option.some.inj hf
        split
        · exact hle _ hmem
        · exact hold_inv.2.1 hdone f0 hof
    · exact hold_inv.2.1 hdone f hf

#print axioms receiveArrival_finDone_false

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

/-- A consumed FIN leaves no queued receive positions on a valid event trace. -/
theorem receiveState_queued_empty_of_finDone {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe)
    (hrs : receiveState a p = some rs) (hfin : rs.finDone = true) :
    rs.queued = [] := by
  have inv := receiveState_finInv_of_valid hEvs
  rw [hrs] at inv
  exact inv.2.2 hfin

#print axioms receiveState_queued_empty_of_finDone

/-- A consumed FIN lies just below RCV.NXT on a valid event trace. -/
theorem receiveState_fin_of_finDone {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe)
    (hrs : receiveState a p = some rs) (hfin : rs.finDone = true) :
    rs.fin = some (rs.next - 1) := by
  have inv := receiveState_finInv_of_valid hEvs
  rw [hrs] at inv
  exact inv.1 hfin

/-- No position at or past `n` lies before `n - 1`. -/
theorem not_le32_lt32_pred (n y : UInt32) (after : le32 n y = true)
    (before : lt32 y (n - 1) = true) : False :=
  no_position_after_next_before_fin n y after (by simp [le32, before])

end TcpLayerTopCloseArriveTwSpec
