import TcpLayerCalls
import TcpLayerTopDataGeneralGoStage
import TcpLayerTopDataGeneralGoIdle
import TcpLayerTopDataGeneralGoAckBuf
import TcpLayerTopDataSend
import TcpLayerTopDataGeneralRowWith
import TcpLayerTopDataGeneralDefs
import TcpLayerTopDataGeneralGoTextBounds
import TcpLayerTopDataProcBurstObs
import TcpLayerTopCloseArriveTextSpecOpenFrame
import TcpLayerTopDataArriveRfcCore
import TcpLayerTopHandshakeSynSentDropSpec
import TcpLayerTopDataGeneralGoHostAckView

/-! # TcpLayerTopDataGeneralGoHost: ColdMaskSound on the slice -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost
open TcpLayerArrive (ok_inj)

section C2Keep
open TcpLayerTopDataGeneralGo
open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow)
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog in
open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst in
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst TcpLayerTopDataProcBurstObs
  TcpLayerTopDataProcNoPend TcpLayerTopFrame in
open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoLog
  TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
open TcpLayerTopDataGeneralGoAckBuf TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog TcpLayerTopFrame in

/-- Clearing `ece_owed` never raises `coldTx`. -/
theorem coldTx_clear_ece {B E : Type} (x : conn.Conn B E)
    (h : coldTx { x with incarnation.ecn := { x.ecn with ece_owed := false } } = true) : coldTx x = true := by
  unfold coldTx at h ⊢
  cases hx : x.ecn.ece_owed
  · simpa [hx] using h
  · simp [hx]

#print axioms coldTx_clear_ece

/-- On the slice `go_slice_keep` reads, the processed row's cold mask is
sound: `arrive_ack_with` leaves it sound, `heard`, `note_timestamp` and the
ECN steps either refresh it (`refresh_cold_mask_sound`) or change no field
it summarises but clear `ece_owed`, `arrive_text`'s own walk
(`arrive_text_established_timer_mask_frame`) keeps it sound, and the last `owes` is not
summarised. -/
theorem go_slice_cold_mask_sound {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (_hrfin : c.recv.fin = false)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ColdMaskSound c' := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hkf1 hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, _⟩ := hkeep
  obtain ⟨-, hcl, hncl⟩ := htail hA
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  have h2recv : c2.recv = c.recv := (hin hrange).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcms2 : ColdMaskSound c2 := (hin hrange).1
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have hcms3 : ColdMaskSound c3 := by rw [hc3eq]; exact hcms2
  -- `note_timestamp`.
  have hcms4 : ColdMaskSound c4 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]; exact hcms3
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]; exact hcms3
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split
        · exact hcms3
        · exact hcms3
  -- The ECN steps.
  have hcms5 : ColdMaskSound c5 := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · exact TcpLayerTopDataUser.refresh_cold_mask_sound iR iM eR eM _ c5 (hc5a hA hce.1 hce.2)
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      obtain ⟨htx, hrx⟩ := hcms4
      unfold tailEcn
      split
      · exact ⟨fun h => htx (coldTx_clear_ece c4 h), fun h => hrx h⟩
      · exact ⟨htx, hrx⟩
  -- The text stage.
  obtain ⟨_, _, hcms6, _⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_established_timer_mask_frame iR iM eR eM
      lwB lwE (by rw [h5st]; exact hest) hcms5 (by rw [stageRing]; exact hwf)
      (by rw [stageRing, stageRuns, h5recv]; exact hruns)
      (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) hbytes hc6
  by_cases h6cl : c6.state = .Closed
  · rw [hcl h6cl]; exact hcms6
  · obtain ⟨u, -, rfl⟩ := hncl h6cl
    exact hcms6

#print axioms go_slice_cold_mask_sound

end C2Keep

end TcpLayerTopDataGeneralGoHost
