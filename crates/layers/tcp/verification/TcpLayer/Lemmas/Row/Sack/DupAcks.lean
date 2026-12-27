import TcpProtoSpec.Endpoint.LossDetection
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # Pure specification lemmas for `hasUnsackedOctet`, `isSackDupAck`, and `sackDupAcks`

Step equations for `sackDupAcks`, monotonicity across non-advancing receipts,
invariance across neutral entries, and soundness of `hasUnsackedOctet` from an
uncovered octet witness against the SACK history. -/

open TcpProtoSpec
open TcpLayerTopRowSackMerge (seqOff seqOff_eq seqOff_ofNat seqOff_rebase
  lt32_base_iff lt32_seqOff_iff le32_seqOff_iff ivCover mergeSackIntervals_cover)

set_option autoImplicit false

namespace TcpLayerTopRowSackDup

section Step

variable {Message : Type}

/-- `sackDupAcks` on an empty trace is zero. -/
theorem sackDupAcks_nil (a : Agreed) :
    sackDupAcks a ([] : List (Entry Message)) = 0 := rfl

/-- One-step unfolding of `sackDupAcks` across an appended entry. -/
theorem sackDupAcks_snoc (a : Agreed) (tr : List (Entry Message)) (e : Entry Message) :
    sackDupAcks a (tr ++ [e]) =
      match e with
      | .received x _ =>
        let afterReset := if acksNew a (proj tr) x then 0 else sackDupAcks a tr
        let inEpAfter := match (lossEpisode a tr).1 with
          | some ep => !(le32 ep.recover (sndState a (proj (tr ++ [e]))).una && acksNew a (proj tr) x)
          | none => false
        if !inEpAfter && isSackDupAck a tr x then afterReset + 1 else afterReset
      | .timerExpired _ => 0
      | _ => sackDupAcks a tr := by
  unfold sackDupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e <;> rfl

/-- A non-receive, non-timeout entry keeps `sackDupAcks`. -/
theorem sackDupAcks_snoc_nonrx (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (h1 : ∀ x m, e ≠ .received x m) (h2 : ∀ t, e ≠ .timerExpired t) :
    sackDupAcks a (tr ++ [e]) = sackDupAcks a tr := by
  rw [sackDupAcks_snoc]
  cases e with
  | received x m => exact absurd rfl (h1 x m)
  | timerExpired t => exact absurd rfl (h2 t)
  | _ => rfl

/-- A list of non-receive, non-timeout entries keeps `sackDupAcks`. -/
theorem sackDupAcks_append_neutral (a : Agreed) (tr es : List (Entry Message))
    (h : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ t, e ≠ .timerExpired t)) :
    sackDupAcks a (tr ++ es) = sackDupAcks a tr := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    have he := h e List.mem_cons_self
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun y hy => h y (List.mem_cons_of_mem e hy)),
      sackDupAcks_snoc_nonrx a tr e he.1 he.2]

/-- A retransmission timeout resets `sackDupAcks` to zero. -/
theorem sackDupAcks_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    sackDupAcks a (tr ++ [.timerExpired t]) = 0 := by
  rw [sackDupAcks_snoc]

/-- A receipt that is not processed does not change `sackDupAcks`. -/
theorem sackDupAcks_snoc_received_not_process (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (hact : x.d.action ≠ .process) :
    sackDupAcks a (tr ++ [.received x m]) = sackDupAcks a tr := by
  have hne : (x.d.action == .process) = false := beq_false_of_ne hact
  have hu : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una :=
    TcpLayerTopRowSackMerge.sndState_una_snoc_rx_of_not a (proj tr) x (by simp [hne])
  have hacks : acksNew a (proj tr) x = false := by
    unfold acksNew
    rw [hu]
    rw [Bool.eq_false_iff]
    intro hlt
    have := (TcpProtoSpec.SendStream.lt32_iff _ _).mp hlt
    simp at this
  have hsd : isSackDupAck a tr x = false := by
    unfold isSackDupAck
    simp [hne]
  rw [sackDupAcks_snoc]
  simp [hacks, hsd]

/-- A receipt that does not advance SND.UNA never decreases `sackDupAcks`. -/
theorem sackDupAcks_le_snoc_received_of_not_acksNew (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (hno : acksNew a (proj tr) x = false) :
    sackDupAcks a tr ≤ sackDupAcks a (tr ++ [.received x m]) := by
  rw [sackDupAcks_snoc]
  dsimp only
  rw [hno]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

/-- When no episode runs after a non-advancing receipt with `isSackDupAck = true`,
`sackDupAcks` increments by one. -/
theorem sackDupAcks_snoc_received_inc (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (hno : acksNew a (proj tr) x = false)
    (hnone : (lossEpisode a tr).1 = none) (hsd : isSackDupAck a tr x = true) :
    sackDupAcks a (tr ++ [.received x m]) = sackDupAcks a tr + 1 := by
  rw [sackDupAcks_snoc]
  simp [hno, hnone, hsd]

/-- An arrival adds at most one to the count, and only with a new SACK block. An ACK of new data
starts the count again first. -/
theorem sackDupAcks_snoc_received_bounds (a : Agreed) (tr : List (Entry Message)) (x : Rx)
    (m : RecvMore) :
    (if acksNew a (proj tr) x then 0 else sackDupAcks a tr) ≤ sackDupAcks a (tr ++ [.received x m]) ∧
      sackDupAcks a (tr ++ [.received x m]) ≤
        (if acksNew a (proj tr) x then 0 else sackDupAcks a tr) +
          (if isSackDupAck a tr x then 1 else 0) := by
  rw [sackDupAcks_snoc]
  dsimp only
  generalize (if acksNew a (proj tr) x then 0 else sackDupAcks a tr) = start
  cases isSackDupAck a tr x
  · simp
  · cases (lossEpisode a tr).1 <;> grind

/-- An ACK with a new SACK block counts unless it leaves a loss episode open. -/
theorem sackDupAcks_snoc_received_new {a : Agreed} {tr : List (Entry Message)} {x : Rx}
    (m : RecvMore) (news : isSackDupAck a tr x = true)
    (out : (lossEpisode a tr).1.isSome = true → repairs a tr x = true) :
    sackDupAcks a (tr ++ [.received x m]) =
      (if acksNew a (proj tr) x then 0 else sackDupAcks a tr) + 1 := by
  rw [sackDupAcks_snoc]
  dsimp only
  rw [news]
  unfold repairs at out
  have after : proj (tr ++ [.received x m]) = proj tr ++ [.received x] := List.filterMap_append
  cases episode : (lossEpisode a tr).1 with
  | none => simp
  | some ep =>
    rw [episode] at out
    simp [after, out rfl]

/-- `isSackDupAck` is `false` whenever SACK was not agreed on the trace prefix. -/
theorem isSackDupAck_of_not_sackAgreed (a : Agreed) (tr : List (Entry Message)) (x : Rx)
    (h : sackAgreed (proj tr) = false) :
    isSackDupAck a tr x = false := by
  unfold isSackDupAck
  simp [h]

/-- Without SACK the count is zero. -/
theorem sackDupAcks_of_not_sackAgreed (a : Agreed) (tr : List (Entry Message))
    (h : sackAgreed (proj tr) = false) : sackDupAcks a tr = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    have before : sackAgreed (proj tr) = false := by
      refine Bool.eq_false_iff.mpr fun agreed => Bool.eq_false_iff.mp h ?_
      rw [show proj (tr ++ [e]) = proj tr ++ proj [e] from List.filterMap_append]
      exact TcpLayerTopRowSackMerge.sackAgreed_append agreed _
    rw [sackDupAcks_snoc]
    cases e with
    | received x m => simp [isSackDupAck_of_not_sackAgreed a tr x before, ih before]
    | timerExpired t => rfl
    | _ => exact ih before

end Step

section Soundness

/-- If a SACK block `b` lies strictly past `U'` and at or below `M` (with
`U ≤ U' ≤ M` and `M - U < 2^31`) and contains an octet `p` not covered by any
block in `H`, then `hasUnsackedOctet (UInt32.ofNat U') (UInt32.ofNat M) H b = true`. -/
theorem hasUnsackedOctet_of_uncovered {U U' M p : Nat} {H : List SackBlock} {b : SackBlock}
    (hUU' : U ≤ U') (hU'M : U' ≤ M) (hspan : M - U < 2147483648)
    (hU'l : U' < U + seqOff U b.left)
    (hlr : U + seqOff U b.left < U + seqOff U b.right)
    (hrM : U + seqOff U b.right ≤ M)
    (hpl : U + seqOff U b.left ≤ p) (hpr : p < U + seqOff U b.right)
    (huncov : ∀ e ∈ H,
      ¬ (le32 e.left (UInt32.ofNat p) = true ∧ lt32 (UInt32.ofNat p) e.right = true)) :
    hasUnsackedOctet (UInt32.ofNat U') (UInt32.ofNat M) H b = true := by
  have hbl_reb : seqOff U' b.left = U + seqOff U b.left - U' :=
    seqOff_rebase b.left hUU' (by omega)
  have hbr_reb : seqOff U' b.right = U + seqOff U b.right - U' :=
    seqOff_rebase b.right hUU' (by omega)
  have hM_off : seqOff U' (UInt32.ofNat M) = M - U' :=
    seqOff_ofNat hU'M (by omega)
  have hlt1 : lt32 (UInt32.ofNat U') b.left = true := by
    rw [lt32_base_iff, hbl_reb]; omega
  have hlt2 : lt32 b.left b.right = true := by
    rw [lt32_seqOff_iff U' b.left b.right (by omega) (by omega)]; omega
  have hlt3 : lt32 (UInt32.ofNat U') b.right = true := by
    rw [lt32_base_iff, hbr_reb]; omega
  have hle4 : le32 b.right (UInt32.ofNat M) = true := by
    rw [le32_seqOff_iff U' b.right (UInt32.ofNat M) (by omega) (by omega), hM_off]; omega
  unfold hasUnsackedOctet
  rw [hlt1, hlt2, hlt3, hle4]
  simp only [Bool.and_self, ↓reduceIte, Bool.not_eq_true', List.any_eq_false]
  intro iv hiv hpair
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
  obtain ⟨hlo, hhi⟩ := hpair
  have hbLo : (b.left - UInt32.ofNat U').toNat = U + seqOff U b.left - U' := hbl_reb
  have hbHi : (b.right - UInt32.ofNat U').toNat = U + seqOff U b.right - U' := hbr_reb
  have hqCov : ivCover (mergeSackIntervals (H.filterMap fun e =>
      if lt32 (UInt32.ofNat U') e.right && lt32 e.left e.right && le32 e.right (UInt32.ofNat M) then
        let eLo := if le32 e.left (UInt32.ofNat U') then 0 else (e.left - UInt32.ofNat U').toNat
        let eHi := (e.right - UInt32.ofNat U').toNat
        if eLo < eHi then some (eLo, eHi) else none
      else none)) (p - U') :=
    ⟨iv, hiv, by omega, by omega⟩
  rw [mergeSackIntervals_cover] at hqCov
  obtain ⟨ev, hev, hev1, hev2⟩ := hqCov
  obtain ⟨e, heH, heMap⟩ := List.mem_filterMap.mp hev
  have hu32_sub_add (a b c : UInt32) : (a - b) + (c - a) = c - b := by
    apply UInt32.eq_of_toBitVec_eq
    simp only [UInt32.toBitVec_add, UInt32.toBitVec_sub]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub]
    have ha := a.toBitVec.isLt
    have hb := b.toBitVec.isLt
    have hc := c.toBitVec.isLt
    omega
  by_cases hcond : (lt32 (UInt32.ofNat U') e.right && lt32 e.left e.right &&
      le32 e.right (UInt32.ofNat M)) = true
  · simp only [hcond, ↓reduceIte] at heMap
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨heRgt, heLt⟩, heRle⟩ := hcond
    let eLo : Nat := if le32 e.left (UInt32.ofNat U') then 0 else (e.left - UInt32.ofNat U').toNat
    let eHi : Nat := (e.right - UInt32.ofNat U').toNat
    change (if eLo < eHi then some (eLo, eHi) else none) = some ev at heMap
    by_cases hlt_iv : eLo < eHi
    · simp only [hlt_iv, ↓reduceIte] at heMap
      have hev_eq : ev = (eLo, eHi) := (Option.some.inj heMap).symm
      rw [hev_eq] at hev1 hev2
      dsimp only at hev1 hev2
      have heR_lt : seqOff U' e.right < 2147483648 := (lt32_base_iff U' e.right).mp heRgt |>.2
      have hp_off : seqOff U' (UInt32.ofNat p) = p - U' :=
        seqOff_ofNat (by omega) (by omega)
      have hlt_pr : lt32 (UInt32.ofNat p) e.right = true := by
        rw [lt32_seqOff_iff U' (UInt32.ofNat p) e.right (by omega) heR_lt, hp_off]
        exact hev2
      have hle_lp : le32 e.left (UInt32.ofNat p) = true := by
        by_cases hleU' : le32 e.left (UInt32.ofNat U') = true
        · have hdist : (UInt32.ofNat U' - e.left).toNat < 2147483648 := by
            unfold le32 at hleU'
            by_cases heq : e.left = UInt32.ofNat U'
            · rw [heq, UInt32.sub_self]; decide
            · rw [beq_false_of_ne heq, Bool.false_or] at hleU'
              exact (TcpProtoSpec.SendStream.lt32_iff _ _).mp hleU' |>.2
          have hdist2 : (e.right - e.left).toNat < 2147483648 :=
            (TcpProtoSpec.SendStream.lt32_iff _ _).mp heLt |>.2
          have hsum_rc : (UInt32.ofNat U' - e.left).toNat + (e.right - UInt32.ofNat U').toNat =
              (e.right - e.left).toNat := by
            have h := congrArg UInt32.toNat (hu32_sub_add (UInt32.ofNat U') e.left e.right)
            rw [UInt32.toNat_add] at h
            have hlt_sum : (UInt32.ofNat U' - e.left).toNat + (e.right - UInt32.ofNat U').toNat < 4294967296 := by
              have : (e.right - UInt32.ofNat U').toNat < 2147483648 := heR_lt
              omega
            rw [Nat.mod_eq_of_lt hlt_sum] at h
            exact h
          have hsum_rp : (UInt32.ofNat p - e.left).toNat =
              (UInt32.ofNat U' - e.left).toNat + (p - U') := by
            have h := congrArg UInt32.toNat (hu32_sub_add (UInt32.ofNat U') e.left (UInt32.ofNat p))
            rw [UInt32.toNat_add] at h
            have h1 : (UInt32.ofNat p - UInt32.ofNat U').toNat = p - U' := hp_off
            rw [h1] at h
            have hlt_sum : (UInt32.ofNat U' - e.left).toNat + (p - U') < 4294967296 := by
              have : p - U' < (e.right - UInt32.ofNat U').toNat := hev2
              omega
            rw [Nat.mod_eq_of_lt hlt_sum] at h
            exact h.symm
          unfold le32
          by_cases heq : e.left = UInt32.ofNat p
          · rw [heq, beq_self_eq_true, Bool.true_or]
          · rw [beq_false_of_ne heq, Bool.false_or]
            rw [TcpProtoSpec.SendStream.lt32_iff]
            rw [hsum_rp]
            have : p - U' < (e.right - UInt32.ofNat U').toNat := hev2
            omega
        · have hleU'F : le32 e.left (UInt32.ofNat U') = false := Bool.eq_false_iff.mpr hleU'
          have heLo : eLo = seqOff U' e.left := by
            dsimp only [eLo]
            simp only [hleU'F, Bool.false_eq_true, ↓reduceIte]
          rw [heLo] at hev1
          have heL_lt : seqOff U' e.left < 2147483648 := by omega
          rw [le32_seqOff_iff U' e.left (UInt32.ofNat p) heL_lt (by omega), hp_off]
          exact hev1
      exact huncov e heH ⟨hle_lp, hlt_pr⟩
    · simp only [hlt_iv, ↓reduceIte] at heMap
      cases heMap
  · have hcondF := Bool.eq_false_iff.mpr hcond
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at heMap
    cases heMap

end Soundness

#print axioms TcpLayerTopRowSackDup.hasUnsackedOctet_of_uncovered

end TcpLayerTopRowSackDup
