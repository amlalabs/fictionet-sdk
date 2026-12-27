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
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingOurFinSeqNone
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingRetransSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_snoc_received)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentEstFields (SynSentSnd ofNat_succ)
open TcpLayerTopHandshakeSynSentCrossingFields (crossingInc_agreed sndState_crossingInc)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingSync

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore}

/-- `ecn_sync` after the crossing `<SYN>` (RFC 3168 sections 6.1.1, 6.1.2): ECN
is on once our ECN-setup SYN met an ECN-setup SYN; no ECE is owed (the `<SYN>`
carries no honored CE, and none was owed in SYN-SENT); CWR and the "reduced
this window" test are the SYN-SENT log's; no ECE hold runs. -/
theorem crossing_ecn_sync (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynSent)
    (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hsyn : x.seg.isSyn = true) (hinit : x.seg.isInitialSyn = true)
    (hce : x.d.ceHonored = false)
    (hece : row.ecn.ece_owed = false) (_hhold : row.ecn.timer_hold = false)
    (hece' : row'.ecn.ece_owed = row.ecn.ece_owed) (hcwr' : row'.ecn.cwr_owed = row.ecn.cwr_owed)
    (hru : row'.ecn.reduced_until = row.ecn.reduced_until)
    (_hth : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hecnA : row.agreed.ecn = .On → row'.agreed.ecn = .On)
    (hecnS : row.ecn.enabled = .On → x.seg.isEcnSetupSyn = true → row'.agreed.ecn = .On)
    (huna : row'.send.una = row.send.una) (hmx : row'.send.max = row.send.max)
    (hfin : row'.send.fin = row.send.fin) (hiss : row'.send.iss = row.send.iss) :
    Fld.ecn_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnp' : NoProc (proj (entries inc.log)) := hnp
  have hp : proj (entries inc.log) = inc.proto := rfl
  have hold := rowMatchesInc_field hm .ecn_sync
  have hsyns := rowMatchesInc_field hm .syn_sent_syns
  simp only [Fld.holds] at hold hsyns
  obtain ⟨o1, -, -, o4, o5, o6, o7, -, o10⟩ := hold hft
  have hon : ∀ t ∈ txs inc.proto, t.seg.isEcnSetup = true → x.seg.isEcnSetup = true →
      row'.agreed.ecn = .On := by
    intro t ht hte hxe
    have hsynT : t.seg.isSyn = true :=
      TcpLayerTopHandshakeSynSentEstFields.isSyn_of_isEcnSetup hte
    have hmemS : t.seg ∈ ourSyns inc.proto := by
      unfold ourSyns
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, hsynT⟩
    have hen := (hsyns hst t.seg hmemS).2.2.1
    rw [hte] at hen
    have hen' : row.ecn.enabled = .On := by
      revert hen
      cases row.ecn.enabled <;> simp
    refine hecnS hen' ?_
    have hsa : x.seg.isEcnSetupSynAck = false := by
      simp [Segment.isEcnSetupSynAck, Segment.isSynAck, hackf]
    unfold Segment.isEcnSetup at hxe
    rw [hsa, Bool.or_false] at hxe
    exact hxe
  have hect : ectEver (inc.proto ++ [.received x]) = ectEver inc.proto := by
    unfold ectEver; rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  have hcwr : cwrPending a' (inc.proto ++ [.received x]) = cwrPending inc.agreed inc.proto := by
    have h1 : cwrPending a' (inc.proto ++ [.received x]) = cwrPending a' inc.proto := by
      unfold cwrPending
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
      rfl
    rw [h1, TcpLayerTopHandshakeSynSentAgreedEventCommon.cwrPending_agreed inc.agreed a' hnp]
  have he0 : eceOn inc.proto = false := by
    cases hh : eceOn inc.proto
    · rfl
    · have := (o4 (.inr hst)).mp hh
      rw [hece] at this
      cases this
  have he1 : eceOn (inc.proto ++ [.received x]) = false := by
    unfold eceOn at he0 ⊢
    rw [TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.foldl_append, he0]
    simp [hce]
  have hred : reducedThisWindow a' (entries inc.log ++ [.received x m]) =
      reducedThisWindow inc.agreed (entries inc.log) := by
    unfold reducedThisWindow
    rw [TcpLayerTopHandshakeSynSentEstFields.lastReductionOffset_snoc_keep a' _ _
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h),
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp',
      TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx, hp,
      TcpLayerTopHandshakeSynSentCrossingFields.crossing_hoff hs hnp hact hackf hinit,
      TcpLayerTopHandshakePreEstRxTrace.sentNew_snoc_rx,
      ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto, crossingInc_entries]
  intro _
  refine ⟨fun he => ?_, fun he => ?_, fun he _ => ?_, ?_, fun hp' => ?_, fun hco he => ?_,
    fun hr => ?_, fun _ => ?_, ?_⟩
  · rw [hect] at he
    exact hecnA (o1 he)
  · simp only [ecnMayMark, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1.1.1
    exact hon t ht hte he.1.1.2
  · simp only [ecnRequired, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx,
      TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn, List.any_cons,
      List.any_nil, Bool.or_false, Bool.and_eq_true] at he
    obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp he.1
    have hxe : x.seg.isEcnSetup = true := by
      have h2 := he.2
      unfold Segment.isNonEcnSetup at h2
      rw [hsyn] at h2
      simpa using h2
    exact hon t ht hte hxe
  · intro _
    simp only [he1, hece', hece]
  · rw [hcwr] at hp'
    rw [hcwr']
    exact o5 hp'
  · rw [hect] at he
    rw [hcwr]
    rw [hcwr'] at hco
    exact o6 hco he
  · rw [huna, TcpLayerTier1.eceDataEnd_congr hfin hmx, hru] at hr
    rw [hred]
    exact o7 hr
  · intro i x0 m0 hi hp0 _ hmay _ _ _ _ _
    exfalso
    by_cases hlt : i < (entries inc.log).length
    · rw [List.getElem?_append_left hlt] at hi
      exact TcpLayerTopHandshakeSynSentAgreedCongFns.notProc_of_getElem hnp' hi hp0
    · have hle : (entries inc.log).length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hle] at hi
      have hi0 : i - (entries inc.log).length = 0 := by
        cases hd : i - (entries inc.log).length with
        | zero => rfl
        | succ k => rw [hd] at hi; simp at hi
      have hieq : i = (entries inc.log).length := by omega
      subst hieq
      rw [List.take_left' rfl, ecnMayMark_noProc hnp'] at hmay
      cases hmay
  · -- the reduction window's offsets, `reduced_until ≤ SND.MAX` and the marker's cover: the
    -- `<SYN>` records no reduction, sends nothing and acknowledges nothing; the old row was
    -- SYN-SENT, so the old guard holds
    refine TcpLayerTopInv.reductionWindow_keep o10 ?_ ?_
      (TcpLayerTopHandshakeSynSentCrossingFields.crossing_hoff hs hnp hact hackf hinit)
      (by rw [huna]) (TcpLayerTier1.ecnReductionCeiling_congr hiss hmx) (by rw [hru]) (TcpLayerTier1.eceDataEnd_val_congr hfin hmx)
      (fun _ => Or.inr hst) (by rw [hiss])
    · rw [TcpLayerTopHandshakeSynSentEstFields.lastReductionOffset_snoc_keep a' _ _
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h),
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.lastReductionOffset_eqA inc.agreed a' hnp']
    · rw [TcpLayerTopHandshakePreEstRxTrace.sentNew_snoc_rx,
        ← TcpLayerTopHandshakeSynSentAgreedCongFns.sentNew_eqA inc.agreed a' hnp']

end

end TcpLayerTopHandshakeSynSentCrossingSync

namespace TcpLayerTopHandshakeSynSentCrossingSync

open TcpLayerTopHandshakeSynSentEstFacts (agreeTs)

/-- The parts of the row a crossing `<SYN>` leaves that the five fields read
against the SYN-SENT row (RFC 9293 section 3.10.7.3; `heard` restarts the
keep-alive clocks, RFC 9293 section 3.8.4; `agree` takes TS.Recent from the
SYN and stops Karn's measurement when Timestamps go on, RFC 7323 sections 3.2
and 4.1; ECN goes on for an ECN-setup SYN, RFC 3168 section 6.1.1). -/
theorem crossing_sync_native {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    (row.incarnation.idle = .Off →
      after.incarnation.probes_unanswered = row.incarnation.probes_unanswered) ∧
    (row.incarnation.idle = .On → after.incarnation.probes_unanswered = 0#u8 ∧
      after.incarnation.last_heard = clock ∧ after.incarnation.keep_alive_from = clock) ∧
    after.incarnation.last_ack_sent = after.incarnation.recv.next ∧
    after.incarnation.karn =
      { row.incarnation.karn with active := after.incarnation.karn.active } ∧
    (after.incarnation.karn.active = true → row.incarnation.karn.active = true) ∧
    (after.incarnation.agreed.stamps = .Off →
      after.incarnation.karn.active = row.incarnation.karn.active) ∧
    (after.incarnation.agreed.stamps = .On → ∃ p, seg.stamps = some p ∧
      after.incarnation.ts_recent = p.1 ∧ after.incarnation.recv_cold.ts_recent_at = clock) ∧
    (row.incarnation.agreed.ecn = .On → after.incarnation.agreed.ecn = .On) ∧
    (row.incarnation.ecn.enabled = .On → ((seg.flags &&& arrive.ECE) != 0#u8) = true →
      ((seg.flags &&& arrive.CWR) != 0#u8) = true → after.incarnation.agreed.ecn = .On) := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive hshift harr)
  obtain ⟨_, _, _, harr'⟩ := harr'
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at harr'
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj harr')
  obtain ⟨d, hd, hoffH, honH⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  have hcd := TcpLayerArrive.ok_inj hd
  have hc1 : c1.incarnation.karn = row.incarnation.karn ∧ c1.incarnation.ecn = row.incarnation.ecn ∧
      c1.incarnation.agreed = row.incarnation.agreed ∧
      c1.incarnation.state = row.incarnation.state ∧ c1.now = clock := by
    cases hid : row.incarnation.idle with
    | Off =>
      have e := hoffH hid
      subst hcd
      subst e
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | On =>
      obtain ⟨tm, e, -⟩ := honH hid
      subst hcd
      subst e
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hpOff : row.incarnation.idle = .Off →
      c1.incarnation.probes_unanswered = row.incarnation.probes_unanswered := by
    intro hid
    have e := hoffH hid
    subst hcd
    subst e
    rfl
  have hpOn : row.incarnation.idle = .On → c1.incarnation.probes_unanswered = 0#u8 ∧
      c1.incarnation.last_heard = clock ∧ c1.incarnation.keep_alive_from = clock := by
    intro hid
    obtain ⟨tm, e, -⟩ := honH hid
    subst hcd
    subst e
    exact ⟨rfl, rfl, rfl⟩
  generalize hX : ({ c1 with
      incarnation :=
        { c1.incarnation with
          last_ack_sent := nxt
          recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
          recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } } : conn.Conn B E) = X
    at hagree
  have hXst : X.incarnation.state = .SynSent := by subst hX; exact hc1.2.2.2.1.trans hst
  have hXk : X.incarnation.karn = row.incarnation.karn := by subst hX; exact hc1.1
  have hXe : X.incarnation.ecn = row.incarnation.ecn := by subst hX; exact hc1.2.1
  have hXa : X.incarnation.agreed = row.incarnation.agreed := by subst hX; exact hc1.2.2.1
  have hXn : X.now = clock := by subst hX; exact hc1.2.2.2.2
  have hXl : X.incarnation.last_ack_sent = X.incarnation.recv.next := by subst hX; rfl
  have hXpOff : row.incarnation.idle = .Off →
      X.incarnation.probes_unanswered = row.incarnation.probes_unanswered := by
    subst hX; exact hpOff
  have hXpOn : row.incarnation.idle = .On → X.incarnation.probes_unanswered = 0#u8 ∧
      X.incarnation.last_heard = clock ∧ X.incarnation.keep_alive_from = clock := by
    subst hX; exact hpOn
  obtain ⟨_, _, _, _, -, -, -, hc2, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM X mss ws seg.stamps
      sack_perm shift c2 _ hXst rfl hagree
  subst hc2
  refine ⟨hXpOff, hXpOn, hXl,
    agreeTs_karn_eta (TcpLayerUser.connSynTimestampOffer X) X seg.stamps hXk,
    fun ha => ?_, fun hoffS => ?_, fun hon => ?_, fun he => ?_, fun hen hece hcwr => ?_⟩
  · rw [← hXk]
    exact agreeTs_karn_imp (TcpLayerUser.connSynTimestampOffer X) X seg.stamps ha
  · have e := stamps_of_ite _ _ _ hoffS (by rfl)
    rw [← hXk]
    exact agreeTs_karn_off (TcpLayerUser.connSynTimestampOffer X) X seg.stamps e
  · have e := stamps_of_ite _ _ _ hon (by rfl)
    obtain ⟨p, hp, h1, h2⟩ := agreeTs_ts_on (TcpLayerUser.connSynTimestampOffer X) X seg.stamps e
    exact ⟨p, hp, h1, h2.trans hXn⟩
  · exact ite_ecn_on _ _ _ (by rfl) (by
      show X.incarnation.agreed.ecn = _
      rw [hXa]
      exact he)
  · exact ite_ecn_pos _ _ _ (by
      unfold TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup
      show ((match X.incarnation.ecn.enabled with | .On => true | .Off => false) &&
        ((seg.flags &&& arrive.ECE) != 0#u8) && ((seg.flags &&& arrive.CWR) != 0#u8)) = true
      rw [hXe, hen, hece, hcwr]
      try rfl) (by rfl)

end TcpLayerTopHandshakeSynSentCrossingSync

#print axioms TcpLayerTopHandshakeSynSentCrossingSync.crossing_ecn_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native
