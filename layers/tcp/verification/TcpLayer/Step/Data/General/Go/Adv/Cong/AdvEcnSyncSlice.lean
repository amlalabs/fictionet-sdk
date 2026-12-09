import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvCong

open TcpLayerArrive (ok_inj bind_ok_inv)

section Inner

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

theorem congestion_eta_recovery (c : congestion.Congestion) :
    ({ c with recovery := c.recovery } : congestion.Congestion) = c := rfl

end Inner

section CongSync

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep sum_range_add foldl_max_range_add
  get_at_arrival get_after_arrival take_after_arrival index_split)

theorem headEs_neutral {M : Type} (t : Nat) (optRtt optUrg : Option Nat) :
    ∀ e ∈ (headEs t optRtt optUrg : List (Entry M)), Neutral e := by
  intro e he
  simp only [headEs, List.mem_append] at he
  rcases he with he | he
  · cases optRtt with
    | none => simp [optEntry] at he
    | some r => simp only [optEntry, List.mem_singleton] at he; exact Or.inl ⟨t, r, he⟩
  · cases optUrg with
    | none => simp [optEntry] at he
    | some n =>
      simp only [optEntry, List.mem_singleton] at he
      exact Or.inr (Or.inr (Or.inl ⟨t, _, he⟩))

end CongSync

section EcnOff

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! ## `ecn_sync` after an advancing ACK with ECN off -/

/-- `RowMatchesInc.ecn_sync` of the processed row after an advancing ACK on a
row with ECN off, from row facts: the run keeps the agreement and the ECN
state, SND.UNA does not go back and SND.MAX is kept. The record's new log is
the receive, its RTT sample and urgent report, and a congestion record. Three
premises are facts of a row with ECN off that `RowMatchesInc` does not state:
no ECN-Echo owed (`hoff`), no RFC 3168 hold timer (`hhold0`), and no
reduction window running (`hru`, on the data end `TcpLayerTier1.eceDataEnd`;
`reduced_until` only moves when ECN is on). With `hst'` (the processed row
not in SYN-SENT) the reduction marker (clause 11) has no guard to meet. -/
theorem adv_ecn_sync_open {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hntw : c.state ≠ .TimeWait)
    (hsynx : x.seg.header.flags.syn = false) (hce0 : x.d.ceHonored = false)
    (hecn : c.agreed.ecn = .Off) (hoff : c.ecn.ece_owed = false)
    (hhold0 : c.ecn.timer_hold = false)
    (hru : ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val))
    (hagr : c'.agreed = c.agreed) (hecnK : c'.ecn = c.ecn)
    (huna : c.send.una.val ≤ c'.send.una.val) (hmax : c'.send.max = c.send.max)
    (hfin : c'.send.fin = c.send.fin) (hst' : c'.state ≠ .SynSent) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  dsimp only [Fld.holds]
  intro _
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  have hq3 : ∀ e ∈ hs ++ [Entry.congestion t cv], Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv]) := by
    rw [procInc_entries, htr]
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  have hagrI : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  have hproj : proj tr = inc.proto := rfl
  rw [hent, hproto, hagrI, hagr, hecnK]
  obtain ⟨o1, o2, o3, o4, o5, o6, -, o9, -, -⟩ := hm.ecn_sync hft
  have hece0 : eceOn inc.proto = false := by
    cases h : eceOn inc.proto
    · rfl
    · rw [o4.mp h] at hoff; cases hoff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]; exact o1
  · rw [TcpLayerTopDataGeneralGoSameAckFields.ecnMayMark_snoc_nonsyn _ _ hsynx]; exact o2
  · rw [TcpLayerTopDataGeneralGoSameAckFields.ecnRequired_snoc_nonsyn _ _ hsynx,
      TcpLayerTopDataGeneralGoSameAckFields.peerSyn_snoc_nonsyn _ _ hsynx]; exact o3
  · rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open, hce0, hoff, hece0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  · rw [TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_received]; exact o5
  · intro hc hev
    rw [TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received] at hev
    rw [TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_received]
    exact o6 hc hev
  · intro hg
    exfalso; apply hru
    rw [TcpLayerTier1.eceDataEnd_congr hfin hmax] at hg
    rcases hg with h | h
    · left; omega
    · right; exact h
  · intro _ i y my hi hpr hecey hmay hred cv0 hcv hcw hnote
    by_cases hlt : i < tr.length
    · have hi' : tr[i]? = some (.received y my) := by
        rw [List.getElem?_append_left hlt] at hi; exact hi
      have htake : (tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv])).take i =
          tr.take i := List.take_append_of_le_length (le_of_lt hlt)
      rw [htake] at hmay hred hcv
      obtain ⟨h1, -⟩ := o9 hntw i y my hi' hpr hecey hmay hred cv0 hcv hcw
        (fun j hij hjlt e' hj => hnote j hij
          (by have h' : j < tr.length := hjlt; rw [List.length_append]; omega) e'
          (by rw [List.getElem?_append_left hjlt]; exact hj))
      rw [hhold0] at h1; cases h1
    · have hge : tr.length ≤ i := Nat.le_of_not_lt hlt
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        have htake : (tr ++ Entry.received x m :: (hs ++ [Entry.congestion t cv])).take
            tr.length = tr := List.take_left' rfl
        rw [htake, hproj] at hmay
        rw [o2 hmay] at hecn; cases hecn
      · exfalso
        obtain ⟨j, rfl⟩ : ∃ j, i = tr.length + 1 + j := ⟨i - tr.length - 1, by omega⟩
        rw [TcpLayerTopDataGeneralGoSameAckCong.get_after_arrival] at hi
        rcases hq3 _ (List.mem_of_getElem? hi) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · have marker : c.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd c.send).val :=
      Nat.lt_of_not_ge (fun bound => hru (Or.inr bound))
    refine ⟨fun hg => ?_, marker.le.trans ((TcpLayerTier1.eceDataEnd_le_max c.send).trans ?_), ?_⟩
    · exfalso; apply hru
      rw [TcpLayerTier1.eceDataEnd_congr hfin hmax] at hg
      rcases hg with h | h
      · left; omega
      · right; exact h
    · rw [← hmax]
      exact Nat.le_max_left _ _
    · -- the reduction marker: ECN off and not SYN-SENT, so its guard fails
      unfold MarkerCovers
      intro g
      rcases g with h | h
      · rw [hecn] at h; cases h
      · exact absurd h hst'

#print axioms adv_ecn_sync_open

end EcnOff

section EcnSlice

open TcpProtoSpec
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataHostBurst TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `ecn_sync` of the processed row on the advancing slice outside fast recovery
with Reno and no previous loss window (ECN off): the ACK check keeps the ECN state (`adv_open_congestion`), and with
ECN off the receive tail's `<CWR>` and CE steps do nothing
(`go_slice_ecn_tail`). `hoff`, `hhold0` and `hru` are `adv_ecn_sync_open`'s. -/
theorem adv_ecn_sync_slice (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat}
    {cv : CongestionVars}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hcex : x.d.ceHonored = (ce && ecnOn c))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hreno : c.settings.algorithm = .Reno) (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (quiet : c2.congestion.recovery ≠ .Fast)
    (hoff : c.ecn.ece_owed = false) (hhold0 : c.ecn.timer_hold = false)
    (hru : ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val)) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t cv]))) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨view, -, -, -, est2, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, -, -, -, -, -, -, -, -, -, vst, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle
      hedge hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    rangeInside.window_range
  have inRangeFacts := inside rangeInside
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have agr2 := inRangeFacts.agreed_kept
  have a_fa := inRangeFacts.fin_transition
  have fin2 : c2.send.fin = c.send.fin := by
    obtain ⟨hF, hT⟩ := a_fa
    have hne1 : c.state ≠ .FinWait1 := by rw [hest]; intro hh; cases hh
    have hne2 : c.state ≠ .Closing := by rw [hest]; intro hh; cases hh
    have hne3 : c.state ≠ .LastAck := by rw [hest]; intro hh; cases hh
    exact bool_cases' (fun h => (hF h).2.2.2.2.2.1)
      (fun h => ((hT h).2.2.2 hne1 hne2 hne3).2.2.2.2.2.1)
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  obtain ⟨-, -, -, -, -, -, hecn2⟩ := adv_open_congestion (iR := iR) (iM := iM) lwE env.sacked
    hlim env.cong.1 hest hiu hgo hlift hadv range.2 hreno hnf hecn hprev quiet
  have hoffc : ecnOn c = false := by unfold ecnOn; rw [hecn]
  have hoff2 : ecnOn c2 = false := by unfold ecnOn; rw [agr2, hecn]
  have hecnK : c'.ecn = c.ecn := by
    rw [tecn, ← hecn2]
    unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
    rw [hoff2, Bool.and_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold TcpLayerTopDataGeneralGo.tailEcn
    have : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = false := by rw [agr2, hecn]; rfl
    rw [this, Bool.false_and]
    rfl
  exact adv_ecn_sync_open hm hft (by rw [hest]; intro h; cases h) hsyn
    (by rw [hcex, hoffc, Bool.and_false]) hecn hoff hhold0 hru (by rw [tagr, agr2]) hecnK
    (by rw [vsend, una2']; exact Nat.le_of_lt hadv) (by rw [vsend, max2])
    (by rw [vsend, fin2]) (by rw [vst, est2.eq_of_ne (by rw [hest]; intro h; cases h), hest]; intro h; cases h)

#print axioms adv_ecn_sync_slice

end EcnSlice
end TcpLayerTopDataGeneralGoAdvCong
