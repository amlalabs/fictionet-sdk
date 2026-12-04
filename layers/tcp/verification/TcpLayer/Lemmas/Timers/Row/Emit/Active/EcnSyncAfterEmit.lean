import Endpoints
import TcpProtoSpec.Replies
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersRowEmit
open TcpLayerTopTimersEmitRow
open TcpLayerTopTimersEmitSent
open TcpLayerTopTimersBurstSent
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

section AliveKarnRetransEcnActiveFields

/-- `RowMatchesInc.ecn_sync` across `Layer.emit`. -/
theorem ecn_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hect_ecn : tx.ect = true → row.agreed.ecn = .On)
    (hect_clear_cwr : tx.ect = true →
      (!tx.seg.header.flags.syn && newData inc.agreed inc.proto tx.seg &&
        !isProbe inc.agreed inc.proto tx.seg) = true)
    (hacked_flight_le_sentNew : row.send.una.val < row.ecn.reduced_until.val →
      0 < newOctets inc.agreed inc.proto tx.seg →
      ackedStreamOffset inc.agreed inc.proto + (row.ecn.reduced_until.val - row.send.una.val) ≤
        sentNew inc.agreed (entries inc.log))
    (hecn_setup_ecn : tx.seg.isEcnSetup = true →
      ((peerSyns inc.proto).any (·.isEcnSetup) = true ∨
        (!(peerSyns inc.proto).any (·.isNonEcnSetup) = true ∧ (peerSyn inc.proto).isSome = true)) →
      row.agreed.ecn = .On)
    (hcwr_step :
      let clearCwr : Bool :=
        !tx.seg.header.flags.syn && newData inc.agreed inc.proto tx.seg &&
        !isProbe inc.agreed inc.proto tx.seg
      (row.agreed.ecn = .On →
        row'.ecn.cwr_owed = if clearCwr then false else row.ecn.cwr_owed) ∧
      (row.agreed.ecn = .Off → row'.ecn.cwr_owed = row.ecn.cwr_owed))
    (hece_eq : row'.ecn.ece_owed = row.ecn.ece_owed)
    (hhold_eq : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hru_eq : row'.ecn.reduced_until = row.ecn.reduced_until)
    (htimer_ge : row.state ≠ .TimeWait → row.ecn.timer_hold = true →
      row.timers.retransmit.val ≤ row'.timers.retransmit.val)
    (hnew_octets : newOctets inc.agreed inc.proto tx.seg =
      pl.seq.val + pl.text.val - max row.send.max.val pl.seq.val)
    (newTextSynSent : 0 < newOctets inc.agreed inc.proto tx.seg →
      row.send.iss.val < row.send.max.val)
    (hde_mono : (TcpLayerTier1.eceDataEnd row.send).val ≤
      (TcpLayerTier1.eceDataEnd row'.send).val)
    (hdata_end : newOctets inc.agreed inc.proto tx.seg = 0 ∨
      pl.seq.val + pl.text.val ≤ (TcpLayerTier1.eceDataEnd row'.send).val)
    (hde_le : max (TcpLayerTier1.eceDataEnd row'.send).val (row'.send.iss.val + 1) ≤
      max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) +
        newOctets inc.agreed inc.proto tx.seg) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      (ectEver inc2.proto = true → row'.agreed.ecn = .On) ∧
      (ecnMayMark inc2.proto = true → row'.agreed.ecn = .On) ∧
      (ecnRequired inc2.proto = true → (peerSyn inc2.proto).isSome = true → row'.agreed.ecn = .On) ∧
      (eceOn inc2.proto = true ↔ row'.ecn.ece_owed = true) ∧
      (cwrPending inc2.agreed inc2.proto = true → row'.ecn.cwr_owed = true) ∧
      (row'.ecn.cwr_owed = true → ectEver inc2.proto = true →
        cwrPending inc2.agreed inc2.proto = true) ∧
      ((row'.send.una.val < row'.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
        reducedThisWindow inc2.agreed (entries inc2.log) = true) ∧
      (row'.state ≠ .TimeWait →
        let tr := entries inc2.log
        ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
          x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
          reducedThisWindow inc2.agreed (tr.take i) = false →
          ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
          (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
            e'.ecnHoldExpiry? = none) →
          row'.ecn.timer_hold = true ∧
          min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc2.agreed tr i)
            (seq.FAR.val : Rat) ≤ (row'.timers.retransmit.val : Rat)) ∧
      ((row'.send.una.val < row'.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
        ∃ off, lastReductionOffset inc2.agreed (entries inc2.log) = some off ∧
          (row'.send.una.val < row'.ecn.reduced_until.val →
            sentNew inc2.agreed (entries inc2.log) ≤ off ∨
            ackedStreamOffset inc2.agreed inc2.proto +
              (row'.ecn.reduced_until.val - row'.send.una.val) ≤ off) ∧
          ((TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val →
            sentNew inc2.agreed (entries inc2.log) ≤ off)) ∧
      row'.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row'.send ∧
      MarkerCovers (row'.agreed.ecn = .On ∨ row'.state = .SynSent) inc2.agreed (entries inc2.log)
        (TcpLayerTier1.eceDataEnd row'.send).val row'.send.iss.val row'.ecn.reduced_until.val := by
  intro inc2 _
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  obtain ⟨hect0, hmm0, hreq0, hece0, hcwr1, hcwr2, hrtw0, hrec0, hoff0, hru_le0, hcov0⟩ :=
    hrm0.ecn_sync hft
  have hecn_eq : row'.agreed.ecn = row.agreed.ecn := by
    show row'.incarnation.agreed.ecn = row.incarnation.agreed.ecn; rw [hcore.agreed_eq]
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hmax_mono : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
  have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
    constructor
    · intro h; rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm.trans h
      · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
      · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
      · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
    · intro h
      have h' : row.incarnation.state = .TimeWait := h
      rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · exact e.trans h'
      · rw [h'] at e; cases e
      · rw [h'] at e; cases e
      · rw [h'] at e; cases e
  have hlro_eq : lastReductionOffset inc.agreed (entries inc.log ++ [.sent tx more]) =
      lastReductionOffset inc.agreed (entries inc.log) := by
    unfold lastReductionOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hack_off_eq : ackedStreamOffset inc.agreed (inc.proto ++ [.sent tx]) =
      ackedStreamOffset inc.agreed inc.proto := by
    unfold ackedStreamOffset
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    cases hi : (sndState inc.agreed inc.proto).iss with
    | none => simp
    | some _ =>
      have huna : (sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .sent tx)).una =
          (sndState inc.agreed inc.proto).una := by
        rw [← TcpLayerTopTimersSendRfc.sndState_snoc_sent]
        exact sndState_una_snoc_sent_of_not_first_syn _ _ _ (Or.inl (by simp [hi]))
      have hlt_f : lt32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).una = false := by
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        unfold TcpProtoSpec.Before.lt32
        simp
      simp [huna, hlt_f]
  have hsn_eq : sentNew inc.agreed (entries inc.log ++ [.sent tx more]) =
      sentNew inc.agreed (entries inc.log) + newOctets inc.agreed inc.proto tx.seg := by
    unfold sentNew
    rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
    rfl
  rw [hent2, hproto2, hag2, hecn_eq, hece_eq, hhold_eq, hru_eq, huna']
  have h1 : ectEver (inc.proto ++ [.sent tx]) = true → row.agreed.ecn = .On := by
    rw [TcpLayerTopTimersSendRfc.ectEver_snoc_sent, Bool.or_eq_true]
    rintro (h | h); exact hect0 h; exact hect_ecn h
  have h2 : ecnMayMark (inc.proto ++ [.sent tx]) = true → row.agreed.ecn = .On := by
    unfold ecnMayMark
    rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      List.any_append, List.any_append]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      List.any_cons, List.any_nil, Bool.or_false]
    rintro ⟨⟨⟨hsetup | htx_setup, hpeer⟩, hno_non, _⟩, hpeer_no_non⟩
    · exact hmm0 (by unfold ecnMayMark; simp [hsetup, hpeer, hno_non, hpeer_no_non])
    · exact hecn_setup_ecn htx_setup (Or.inl hpeer)
  have h3 : ecnRequired (inc.proto ++ [.sent tx]) = true →
      (peerSyn (inc.proto ++ [.sent tx])).isSome = true → row.agreed.ecn = .On := by
    rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
    unfold ecnRequired
    rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, List.any_append]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_cons, List.any_nil,
      Bool.or_false]
    rintro ⟨hsetup | htx_setup, hpeer⟩ hpeer_seen
    · exact hreq0 (by unfold ecnRequired; simp [hsetup, hpeer]) hpeer_seen
    · exact hecn_setup_ecn htx_setup (Or.inr ⟨by simp [hpeer], hpeer_seen⟩)
  have h4 : eceOn (inc.proto ++ [.sent tx]) = true ↔ row.ecn.ece_owed = true := by
    rw [TcpLayerTopTimersSendRfc.eceOn_snoc_sent]; exact hece0
  have h5 : cwrPending inc.agreed (inc.proto ++ [.sent tx]) = true → row'.ecn.cwr_owed = true := by
    rw [TcpLayerTopTimersSendRfc.cwrPending_snoc_sent]
    cases hcl : (!tx.seg.header.flags.syn && newData inc.agreed inc.proto tx.seg &&
        !isProbe inc.agreed inc.proto tx.seg) with
    | true => simp
    | false =>
      intro hcp
      cases hecn : row.agreed.ecn with
      | On => rw [hcwr_step.1 hecn]; simp only [hcl, Bool.false_eq_true, ↓reduceIte]; exact hcwr1 hcp
      | Off => rw [hcwr_step.2 hecn]; exact hcwr1 hcp
  have h6 : row'.ecn.cwr_owed = true → ectEver (inc.proto ++ [.sent tx]) = true →
      cwrPending inc.agreed (inc.proto ++ [.sent tx]) = true := by
    intro hcwr' hect'
    have hon : row.agreed.ecn = .On := h1 hect'
    rw [hcwr_step.1 hon] at hcwr'
    rw [TcpLayerTopTimersSendRfc.cwrPending_snoc_sent]
    cases hcl : (!tx.seg.header.flags.syn && newData inc.agreed inc.proto tx.seg &&
        !isProbe inc.agreed inc.proto tx.seg) with
    | true => simp only [hcl, ↓reduceIte] at hcwr'; cases hcwr'
    | false =>
      simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hcwr' ⊢
      rw [TcpLayerTopTimersSendRfc.ectEver_snoc_sent, Bool.or_eq_true] at hect'
      rcases hect' with hold_ect | htx_ect
      · exact hcwr2 hcwr' hold_ect
      · have := hect_clear_cwr htx_ect
        rw [this] at hcl; cases hcl
  have h10 : (row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row'.send).val ≤ row.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset inc.agreed (entries inc.log ++ [.sent tx more]) = some off ∧
        (row.send.una.val < row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log ++ [.sent tx more]) ≤ off ∨
          ackedStreamOffset inc.agreed (inc.proto ++ [.sent tx]) +
            (row.ecn.reduced_until.val - row.send.una.val) ≤ off) ∧
        ((TcpLayerTier1.eceDataEnd row'.send).val ≤ row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log ++ [.sent tx more]) ≤ off) := by
    intro hdisj
    have hdisj0 : row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val :=
      hdisj.imp id (fun h => Nat.le_trans hde_mono h)
    obtain ⟨off, hoff, h_u, h_m⟩ := hoff0 hdisj0
    refine ⟨off, by rw [hlro_eq]; exact hoff, fun hlt_u => ?_, fun hle_m => ?_⟩
    · rw [hack_off_eq, hsn_eq]
      rcases h_u hlt_u with hsn | ha
      · rcases Nat.eq_zero_or_pos (newOctets inc.agreed inc.proto tx.seg) with empty | positive
        · exact Or.inl (by omega)
        · have := hacked_flight_le_sentNew hlt_u positive
          exact Or.inr (by omega)
      · exact Or.inr ha
    · rw [hsn_eq]
      have hno_new : newOctets inc.agreed inc.proto tx.seg = 0 := by
        rcases hdata_end with h0 | hle
        · exact h0
        · by_contra nonzero
          have sent := newTextSynSent (Nat.pos_of_ne_zero nonzero)
          have marker : row.ecn.reduced_until.val ≤ row.send.max.val := by
            simpa only [TcpLayerTier1.ecnReductionCeiling_eq_max sent] using hru_le0
          have hmax_le : row.send.max.val ≤ max row.send.max.val pl.seq.val := Nat.le_max_left _ _
          apply nonzero
          rw [hnew_octets]
          exact Nat.sub_eq_zero_of_le (hle.trans (hle_m.trans (marker.trans hmax_le)))
      have := h_m (Nat.le_trans hde_mono hle_m)
      omega
  have h7 : (row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row'.send).val ≤ row.ecn.reduced_until.val) →
      reducedThisWindow inc.agreed (entries inc.log ++ [.sent tx more]) = true := by
    intro hdisj
    obtain ⟨off, hoff, h_u, h_m⟩ := h10 hdisj
    unfold reducedThisWindow
    rw [hoff]
    simp only [decide_eq_true_eq]
    have hproj_eq : proj (entries inc.log ++ [Entry.sent tx more]) = inc.proto ++ [.sent tx] := by
      simp [proj, List.filterMap_append, Entry.event?]; rfl
    rw [hproj_eq]
    rcases hdisj with hlt_u | hle_m
    · rcases h_u hlt_u with hsn | ha
      · exact Or.inr hsn
      · left
        have hpos : 0 < row.ecn.reduced_until.val - row.send.una.val := by omega
        omega
    · exact Or.inr (h_m hle_m)
  -- The send keeps the last reduction and `reduced_until`; the data end, from
  -- ISS + 1, moves by at most the new data sent.
  have h11 : MarkerCovers (row.agreed.ecn = .On ∨ row'.state = .SynSent) inc.agreed
      (entries inc.log ++ [.sent tx more]) (TcpLayerTier1.eceDataEnd row'.send).val
      row'.send.iss.val row.ecn.reduced_until.val := by
    intro g off hoff
    rw [hlro_eq] at hoff
    have hG : row.agreed.ecn = .On ∨ row.state = .SynSent := by
      refine g.imp id (fun h => ?_)
      rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm.trans h
      · change row'.incarnation.state = .SynSent at h; rw [e] at h; cases h
      · change row'.incarnation.state = .SynSent at h; rw [e] at h; cases h
      · change row'.incarnation.state = .SynSent at h; rw [e] at h; cases h
    have hc := hcov0 hG off hoff
    have hd := hde_le
    rw [hsn_eq]
    generalize max (TcpLayerTier1.eceDataEnd row.send).val (row.send.iss.val + 1) = X at hc hd
    generalize max (TcpLayerTier1.eceDataEnd row'.send).val (row'.send.iss.val + 1) = X' at hd ⊢
    omega
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h10,
    hru_le0.trans (TcpLayerTier1.ecnReductionCeiling_mono hcore.send_iss_eq.symm hmax_mono), h11⟩
  · intro hntw'
    dsimp only
    intro i x m hget hact hece hmm hrtw c hcong hcwnd hno_exp
    have hntw0 : row.state ≠ .TimeWait := fun h => hntw' (htw_iff.mpr h)
    have hiL : i < (entries inc.log).length := by
      have hi_lt : i < (entries inc.log ++ [Entry.sent tx more]).length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        cases hget
      by_contra hge
      have hi_eq : i = (entries inc.log).length := by simp at hi_lt; omega
      subst hi_eq
      simp at hget
    rw [List.getElem?_append_left hiL] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hmm hrtw hcong
    obtain ⟨hh0, hrto0⟩ := hrec0 hntw0 i x m hget hact hece hmm hrtw c hcong hcwnd
      (fun j hj1 hj2 e' hge => hno_exp j hj1 (by simp; omega) e' (by rw [List.getElem?_append_left hj2]; exact hge))
    have htw_le : ∀ (xs : List (Entry Msg)), (xs.takeWhile Entry.isReaction).length ≤ xs.length := by
      intro xs; induction xs with
      | nil => exact Nat.le_refl 0
      | cons e es ih =>
        unfold List.takeWhile; cases Entry.isReaction e <;> simp; omega
    have hre_lt : reactionEnd (entries inc.log) i ≤ (entries inc.log).length := by
      unfold reactionEnd; dsimp only
      have h1 := htw_le ((entries inc.log).drop (i + 1))
      rw [List.length_drop] at h1; omega
    have hre_eq : reactionEnd (entries inc.log ++ [Entry.sent tx more]) i = reactionEnd (entries inc.log) i := by
      unfold reactionEnd; dsimp only
      rw [List.drop_append_of_le_length (by omega), List.takeWhile_append]
      split
      · rename_i htw_eq; simp [Entry.isReaction]; rw [List.length_drop] at htw_eq; exact htw_eq.symm
      · rfl
    have hrto_eq : rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [Entry.sent tx more]) i =
        rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i := by
      unfold rtoAtReaction; rw [hre_eq, List.take_append_of_le_length hre_lt]
    have hle_rat : (row.timers.retransmit.val : Rat) ≤ (row'.timers.retransmit.val : Rat) := by
      exact_mod_cast htimer_ge hntw0 hh0
    exact ⟨hh0, by rw [hrto_eq]; exact le_trans hrto0 hle_rat⟩

end AliveKarnRetransEcnActiveFields

#print axioms ecn_sync_after_emit
end TcpLayerTopTimersRowEmitActive
