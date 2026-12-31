import TcpLayer.Lemmas.Data.EcnRefused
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
import TcpLayer.Effect.Output.SentSynAck
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynSentEarlyEmptyOfRowsInv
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
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section AliveKarnRetransEcnActiveFields

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A committed repeated SYN,ACK covers the native data end and records no new
stream bytes. Other wire sends preserve the old ECN reduction boundary. -/
theorem ecn_boundary_after_send {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {tx : Tx} {end1 : U64}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state)
    (flags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row s'.built.plan)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (first : TcpLayerTopRowReads.FirstSynAckOwed row inc) (finPast : TcpLayerTopRowReads.FinPastIss row)
    (core : SentCorePreserved row row') (cursor : SentCursor row s'.built.plan row' end1)
    (synBit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (ackBit : tx.seg.header.flags.ack = s'.built.plan.flags.val.testBit 4)
    {net : Network} {cfg : LocalConfig}
    (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe)
    (rules : SendRules net cfg inc.agreed inc.proto tx)
    (newCount : newOctets inc.agreed inc.proto tx.seg =
      s'.built.plan.seq.val + s'.built.plan.text.val - max row.send.max.val s'.built.plan.seq.val)
    (monotone : (TcpLayerTier1.eceDataEnd row.send).val ≤ (TcpLayerTier1.eceDataEnd row'.send).val)
    (reduced : row'.incarnation.ecn.reduced_until =
      (TcpEffect.sentHandshakeFields row s'.built.plan row.incarnation.send.max row'.incarnation.send).2) :
    if repeatsOutstandingSynAck inc.agreed inc.proto tx.seg then
      newOctets inc.agreed inc.proto tx.seg = 0 ∧
      max (TcpLayerTier1.eceDataEnd row'.send).val (row'.send.iss.val + 1) ≤ row'.ecn.reduced_until.val ∧
      row'.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row'.send
    else row'.ecn.reduced_until = row.ecn.reduced_until := by
  have wf := (rows.slot_wf at_ row slot).connected four
  obtain ⟨_, _, _, _, _, _, _, _, _, ceiling, _⟩ := matched.ecn_sync four
  have wire := TcpLayerTopTimersRowEmitActive.wireSynAck_iff synBit ackBit
  have guard := first.wire_retry_iff (seqNo := s'.built.plan.seq) four (wf.iss_le_una.trans (wf.una_le_next.trans wf.next_le_max))
    (fun eq => (matched.unsent_syn_no_syns four eq).1) (fun past => (matched.snd_sync four past).2.2.2.1)
    (fun both => by
      obtain ⟨syn, ack⟩ := Bool.and_eq_true_iff.mp both
      have bit := synBit.symm.trans syn
      have ackMask : tx.seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 := by
        rw [ackBit, arrive.ack_mask_iff]
      have noSynSent := (TcpLayerTopTimersRowEmitResidual.emit_syn_ack_iff flags synBit ackMask syn).mp ack
      have una := TcpLayerTopTimersRowEmitResidual.emit_syn_una_iss flags synBit syn noSynSent wf.iss_le_una wf.una_le_next
      exact ⟨((rows.syn_una_iss_sync at_ row slot four).2 una).resolve_left noSynSent, una, (flags.syn_at_iss bit).1⟩)
    events rules
  rw [TcpEffect.sentHandshakeFields_eq] at reduced
  have native : ((s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧
      (TcpEffect.sentSynFin s'.built.plan &&& arrive.SYN) ≠ 0#u8 ∧
      s'.built.plan.seq < row.send.max ∧ row.send_cold.first_syn_ack ≠ .Owed) ↔
      repeatsOutstandingSynAck inc.agreed inc.proto tx.seg = true := by
    constructor
    · rintro ⟨ack, syn, below, seen⟩
      exact guard.mp ⟨wire.mp ⟨ack, syn⟩, below, seen⟩
    · intro repeated
      obtain ⟨both, below, seen⟩ := guard.mpr repeated
      exact ⟨(wire.mpr both).1, (wire.mpr both).2, below, seen⟩
  simp only [native] at reduced
  cases repeated : repeatsOutstandingSynAck inc.agreed inc.proto tx.seg
  · simpa only [repeated, Bool.false_eq_true, ↓reduceIte] using reduced
  · simp only [repeated, ↓reduceIte] at reduced ⊢
    obtain ⟨wireSyn, below, _⟩ := guard.mpr repeated
    have syn := synBit.symm.trans (Bool.and_eq_true_iff.mp wireSyn).1
    obtain ⟨atIss, noText, _⟩ := flags.syn_at_iss syn
    have oldPast : row.send.iss.val < row.send.max.val := atIss ▸ below
    have past : row.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd row.send).val := by
      unfold TcpLayerTier1.eceDataEnd
      cases hf : row.send.fin with
      | None | Queued => exact oldPast
      | Sent pos =>
        have ⟨lo, hi⟩ := finPast four pos hf
        rw [RttProofs.saturating_sub_u64_val]
        change row.send.iss.val + 1 ≤ row.send.max.val - 1
        omega
    have newPast := past.trans monotone
    have newer := TcpLayerTier1.ecnReductionCeiling_mono core.send_iss_eq.symm
      (show row.send.max.val ≤ row'.send.max.val by rw [cursor.max_val]; exact Nat.le_max_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · rw [newCount, noText]; exact Nat.sub_eq_zero_of_le (Nat.le_max_right _ _)
    · change max _ _ ≤ row'.incarnation.ecn.reduced_until.val
      rw [core.send_iss_eq, reduced, TcpEffect.greater_val, Nat.max_eq_left newPast]
      exact Nat.le_max_right _ _
    · change row'.incarnation.ecn.reduced_until.val ≤ _
      rw [reduced, TcpEffect.greater_val]
      exact max_le (ceiling.trans newer) ((TcpLayerTier1.eceDataEnd_le_max _).trans (Nat.le_max_left _ _))

/-- `RowMatchesInc.ecn_sync` across `Layer.emit`. -/
theorem ecn_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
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
    (holdEnd : row'.ecn.hold_end = row.ecn.hold_end)
    (boundary : if repeatsOutstandingSynAck inc.agreed inc.proto tx.seg then
      newOctets inc.agreed inc.proto tx.seg = 0 ∧
      max (TcpLayerTier1.eceDataEnd row'.send).val (row'.send.iss.val + 1) ≤ row'.ecn.reduced_until.val ∧
      row'.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row'.send
      else row'.ecn.reduced_until = row.ecn.reduced_until)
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
      (row'.agreed.ecn = .On ∨ row'.state = .SynSent →
        (eceOn inc2.proto = true ↔ row'.ecn.ece_owed = true)) ∧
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
            (seq.FAR.val : Rat) ≤ (row'.timers.retransmit.val : Rat) ∧
          min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc2.agreed tr i)
            (seq.FAR.val : Rat) ≤ (row'.ecn.hold_end.val : Rat)) ∧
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
  rw [hent2, hproto2, hag2, hecn_eq, hece_eq, hhold_eq, huna']
  have h1 : ectEver (inc.proto ++ [.sent tx]) = true → row.agreed.ecn = .On := by
    rw [TcpLayerTopTimersSendRfc.ectEver_snoc_sent, Bool.or_eq_true]
    rintro (h | h); exact hect0 h; exact hect_ecn h
  have refusal := TcpLayerEcnRefused.ecnRefused_snoc
    (TcpLayerTopTimersSendRfc.peerSyns_snoc_sent inc.proto tx) rfl
  have h2 : ecnMayMark (inc.proto ++ [.sent tx]) = true → row.agreed.ecn = .On := by
    unfold ecnMayMark
    rw [refusal, TcpLayerTopTimersSendRfc.txs_snoc_sent, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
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
    rw [refusal, TcpLayerTopTimersSendRfc.txs_snoc_sent, List.any_append]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_cons, List.any_nil,
      Bool.or_false]
    rintro ⟨hsetup | htx_setup, hpeer⟩ hpeer_seen
    · exact hreq0 (by unfold ecnRequired; simp [hsetup, hpeer]) hpeer_seen
    · exact hecn_setup_ecn htx_setup (Or.inr
        ⟨by simp [TcpLayerEcnRefused.peerSyns_of_not_refused hpeer], hpeer_seen⟩)
  have h4 : row.agreed.ecn = .On ∨ row.state = .SynSent →
      (eceOn (inc.proto ++ [.sent tx]) = true ↔ row.ecn.ece_owed = true) := by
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
  have synSent : row'.state = .SynSent → row.state = .SynSent := by
    intro ss
    change row'.incarnation.state = .SynSent at ss
    rcases hcore.state_step with eq | ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩
    · exact eq.symm.trans ss
    all_goals (rw [eq] at ss; cases ss)
  have window : ((row.send.una.val < row'.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset inc.agreed (entries inc.log ++ [.sent tx more]) = some off ∧
        (row.send.una.val < row'.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log ++ [.sent tx more]) ≤ off ∨
          ackedStreamOffset inc.agreed (inc.proto ++ [.sent tx]) +
            (row'.ecn.reduced_until.val - row.send.una.val) ≤ off) ∧
        ((TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log ++ [.sent tx more]) ≤ off)) ∧
      row'.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row'.send ∧
      MarkerCovers (row.agreed.ecn = .On ∨ row'.state = .SynSent) inc.agreed
        (entries inc.log ++ [.sent tx more]) (TcpLayerTier1.eceDataEnd row'.send).val row'.send.iss.val row'.ecn.reduced_until.val := by
    cases repeated : repeatsOutstandingSynAck inc.agreed inc.proto tx.seg
    · simp only [repeated, Bool.false_eq_true, ↓reduceIte] at boundary
      rw [boundary, hcore.send_iss_eq]
      apply reductionWindow_send ⟨hoff0, hru_le0, hcov0⟩
        (TcpLayerTier1.ecnReductionCeiling_mono hcore.send_iss_eq.symm hmax_mono) hde_mono
        (by
          rw [lastReductionOffset_sent]
          change (if repeatsOutstandingSynAck inc.agreed inc.proto tx.seg then _ else _) = _
          rw [repeated]; rfl) hack_off_eq
      · rw [hsn_eq]
        by_cases none : newOctets inc.agreed inc.proto tx.seg = 0
        · simp [none]
        · have past := newTextSynSent (Nat.pos_of_ne_zero none)
          rw [TcpLayerTier1.ecnReductionCeiling_eq_max past]
          have room := hdata_end.resolve_left none
          apply Nat.add_le_add_left
          rw [hnew_octets]
          exact (Nat.sub_le_sub_right room _).trans (Nat.sub_le_sub_left (Nat.le_max_left _ _) _)
      · intro cu grew
        rw [hsn_eq] at grew
        exact hacked_flight_le_sentNew cu (by omega)
      · rintro (on | ss)
        · exact .inl on
        · exact .inr (synSent ss)
      · rw [hsn_eq]; omega
      · rw [hsn_eq, Nat.add_sub_cancel_left]
        simpa only [hcore.send_iss_eq] using hde_le
    · simp only [repeated, ↓reduceIte] at boundary
      apply reductionWindow_at_sent _ boundary.2.2 boundary.2.1
      rw [hsn_eq, boundary.1, Nat.add_zero, lastReductionOffset_sent]
      change (if repeatsOutstandingSynAck inc.agreed inc.proto tx.seg then _ else _) = _
      rw [repeated]
      rfl
  obtain ⟨h10, ceiling, h11⟩ := window
  have h7 : (row.send.una.val < row'.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row'.send).val ≤ row'.ecn.reduced_until.val) →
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
        have hpos : 0 < row'.ecn.reduced_until.val - row.send.una.val := by omega
        omega
    · exact Or.inr (h_m hle_m)
  refine ⟨h1, h2, h3, fun open_ => h4 (open_.imp_right synSent), h5, h6, h7, ?_, h10, ceiling, h11⟩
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
    obtain ⟨hh0, hrto0, hend0⟩ := hrec0 hntw0 i x m hget hact hece hmm hrtw c hcong hcwnd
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
    exact ⟨hh0, by rw [hrto_eq]; exact le_trans hrto0 hle_rat, by rw [hrto_eq, holdEnd]; exact hend0⟩

end AliveKarnRetransEcnActiveFields

#print axioms ecn_boundary_after_send
#print axioms ecn_sync_after_emit
end TcpLayerTopTimersRowEmitActive
