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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.React.Cong.RecordBounds
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has

/-! # TcpLayerTopDataGeneralGoReactCong: the duplicate ACK test against the log -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
  TcpLayerTopDataRfcLossHost
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactCong

section SameAckBounds
open TcpProtoSpec.HostForm
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralRxBridge (SegRel)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- On the same-ACK slice the arrival is a duplicate ACK of RFC 5681 section 2
exactly when `arrive_ack_with` takes it to `duplicate` with the last window
heard: no text, no FIN, data in flight, and a window equal to the last one. -/
theorem same_ack_dup_iff (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hseg : SegRel sg x.seg) (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val) :
    isDuplicateAck inc.agreed inc.proto x = true ↔
      (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window) := by
  cases hfin : x.seg.header.flags.fin
  · constructor
    · intro hd
      have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
        rw [(hm.snd_sync hft (by have := env.una_le_max; omega)).1]; rfl
      have hsa : (sndState inc.agreed inc.proto).synAcked = true := by
        rw [(hm.snd_sync hft (by have := env.una_le_max; omega)).2.2.2.1]
        exact decide_eq_true hiu
      rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss hsa hsyn hfin] at hd
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hd
      obtain ⟨⟨⟨hne, hempty⟩, -⟩, hwin⟩ := hd
      have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
      have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
        TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
          (by rw [← hfl]; exact hfin)
      have hwin' := (hm.rx_ack_window_sync hft).trans hwin
      refine ⟨?_, by simp [hfin0], ?_, ?_, ?_⟩
      · apply UScalar.eq_of_val_eq
        rw [hseg.text]
        simp only [List.isEmpty_iff] at hempty
        rw [hempty]; rfl
      · by_contra hlt
        apply hne
        have hu : c.send.una.val = c.send.max.val := by have := env.una_le_max; omega
        rw [env.snd_una, env.snd_nxt, hu]
      · cases hh : c.has_rx_ack_window
        · rw [hh] at hwin'; simp at hwin'
        · rfl
      · cases hh : c.has_rx_ack_window
        · rw [hh] at hwin'; simp at hwin'
        · rw [hh] at hwin'
          simp only [ite_true, Option.some.injEq] at hwin'
          rw [hseg.window] at hwin'
          have h2 := congrArg UInt16.toNat hwin'
          rw [UInt16.toNat_ofNat', UInt16.toNat_ofNat'] at h2
          have hb1 : c.last_rx_ack_window.val < 65536 := c.last_rx_ack_window.hBounds
          have hb2 : sg.window.val < 65536 := sg.window.hBounds
          apply UScalar.eq_of_val_eq
          omega
    · rintro ⟨ht, -, hfl, hhas, hlast⟩
      have hempty : x.seg.data.isEmpty = true := by
        have h := hseg.text
        rw [ht] at h
        simp only [List.isEmpty_iff]
        exact List.eq_nil_of_length_eq_zero h.symm
      exact same_ack_isDuplicateAck lwB lwE env hm hft hiu hfl hact
        hack hsyn hfin hempty hak hhas (by rw [hseg.window, hlast])
  · constructor
    · intro hd
      exfalso
      unfold isDuplicateAck at hd
      simp [hfin] at hd
    · rintro ⟨-, h, -⟩
      exfalso
      have := TcpLayerTopDataGeneralGoTextSpec.ne_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
        (by rw [← hseg.flags]; exact hfin)
      rw [this] at h
      cases h
/-- The row counts an ACK as a duplicate exactly when the log does (RFC 5681 section 2). -/
theorem counted_duplicate_iff_log (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg} {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (synced : c.send.iss.val < c.send.una.val)
    (segment : SegRel sg x.seg) (processed : x.d.action = .process)
    (ackFlag : x.seg.header.flags.ack = true) (notSyn : x.seg.header.flags.syn = false)
    (sameAck : x.seg.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una) :
    TcpLayerTopCloseArriveAckSyncSpec.CountedDuplicate c sg ack ↔
      isDuplicateAck inc.agreed inc.proto x = true := by
  have fields (equal) := same_ack_dup_iff lwB lwE env hm four segment synced processed ackFlag notSyn
    (sameAck.mpr equal)
  rw [TcpLayerTopCloseArriveAckSyncSpec.countedDuplicate_iff]
  constructor
  · rintro ⟨⟨equal, flight, _⟩, counts⟩
    exact (fields equal).mpr
      ⟨counts.no_text, by simpa using counts.no_fin, flight, counts.heard, counts.same_window⟩
  · intro duplicate
    have source := duplicate
    unfold isDuplicateAck at source
    simp only [Bool.and_eq_true, beq_iff_eq] at source
    have equal := source.1.2
    rw [env.snd_una] at equal
    obtain ⟨empty, fin, flight, heard, window⟩ := (fields (sameAck.mp equal)).mp duplicate
    exact ⟨⟨sameAck.mp equal, flight, synced⟩, empty, by simpa using fin, heard, window⟩

open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec
  TcpLayerTopCloseArriveCcSpec TcpLayerTopRowRecovery in

/-- The native duplicate entry and the RFC log's fast retransmit guard agree
on the processed receive, including the NewReno recovery point check. -/
theorem duplicate_entry_iff_log (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg} {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (recovery : RowRecovery c inc) (synSent : c.send.iss.val < c.send.max.val)
    (segment : SegRel sg x.seg) (processed : x.d.action = .process)
    (ackFlag : x.seg.header.flags.ack = true) (notSyn : x.seg.header.flags.syn = false)
    (sameAck : x.seg.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una) :
    DuplicateAckEntry c sg ack ↔ entersFastRecovery inc.agreed (entries inc.log) x = true := by
  have establishedRow (acked : c.send.iss.val < c.send.una.val) :
      established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, (hm.snd_sync four synSent).2.2.2.1, decide_eq_true acked]
    rfl
  have finFlag : ((sg.flags &&& arrive.FIN) != 0#u8) = x.seg.header.flags.fin := by
    have readFin := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerHas.has_eq, ← segment.flags] at readFin
    exact TcpLayerArrive.ok_inj readFin
  constructor
  · rintro ⟨source, heard, window, notFast, count, point⟩
    simp only [duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq, finFlag,
      Bool.not_eq_true'] at source
    obtain ⟨⟨⟨⟨equal, empty⟩, noFin⟩, flight⟩, acked⟩ := source
    have text : x.seg.data.isEmpty = true := by
      have len := segment.text
      rw [empty] at len
      exact List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero len.symm)
    have nativeWindow : c.last_rx_ack_window = sg.window := window
    exact TcpLayerTopDataGeneralGo.third_duplicate_enters_fast lwB lwE env hm four
      (establishedRow acked) flight count processed ackFlag notSyn (Bool.eq_false_iff.mpr noFin)
      text (sameAck.mpr equal) heard (by rw [segment.window, nativeWindow]) notFast point
      (recovery.newreno four synSent)
  · intro enters
    unfold entersFastRecovery at enters
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at enters
    obtain ⟨⟨⟨duplicate, count⟩, episode⟩, noEnd⟩ := enters
    have source := duplicate
    unfold isDuplicateAck at source
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at source
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, logAcked⟩, _⟩, _⟩, _⟩, noFin⟩, equal⟩, _⟩ := source
    have acked : c.send.iss.val < c.send.una.val := by
      change (sndState inc.agreed inc.proto).synAcked = true at logAcked
      rw [(hm.snd_sync four synSent).2.2.2.1, decide_eq_true_eq] at logAcked
      exact logAcked
    change x.seg.header.ack = (sndState inc.agreed inc.proto).una at equal
    rw [env.snd_una] at equal
    obtain ⟨empty, _, flight, heard, window⟩ :=
      (same_ack_dup_iff lwB lwE env hm four segment acked processed ackFlag notSyn equal).mp duplicate
    obtain ⟨_, _, _, countLarge, countSync, fast, inRecoveryEpisode, _⟩ :=
      hm.cong_sync four (establishedRow acked)
    have nativeCount : c.congestion.duplicate_acks.val = 2 := by
      by_cases below : c.congestion.duplicate_acks.val < 3
      · exact (countSync below).trans count
      · have many := countLarge.mp (by omega)
        omega
    have notFast : c.congestion.recovery ≠ .Fast := by
      intro entered
      have openEpisode := (fast.mp entered).elim inRecoveryEpisode id
      rw [episode] at openEpisode
      cases openEpisode
    have point := recovery.newrenoNone four synSent noEnd
    refine ⟨?_, heard, window, notFast, nativeCount, ?_⟩
    · simp only [duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq, finFlag,
        Bool.not_eq_true']
      exact ⟨⟨⟨⟨sameAck.mp equal, empty⟩, Bool.eq_false_iff.mp noFin⟩, flight⟩, acked⟩
    · change c.congestion.recover.val < c.send.una.val - 1
      omega

end SameAckBounds

end TcpLayerTopDataGeneralGoReactCong
