import TcpLayerTopDataGeneralGoSameAckReact
import TcpLayerTopHandshakeTickTrace

/-! # The ECN field of the processed row on the same-ACK slice (`TcpLayerTopDataGeneralGoSameAckFields`)

`TcpLayerTopDataGeneralGoSameAckReact.take_general_go_same_ack_quiet` and
`take_general_go_same_ack_third` named the processed row's
`RowMatchesInc.ecn_sync` as the premise `hecn`. This module reads the run's
ECN state and proves that field.

* `go_slice_ecn_tail`: the receive tail after the ACK check keeps the
  agreement and the ECN state, except that `<CWR>` clears `ece_owed` and an
  honored CE mark sets it (`tailEcnCe`).
* `same_ack_ecn_walk`: the ACK check on a same-ACK segment, split at
  `handle_ece` and `duplicate`, for the ECN state and the retransmission
  timer.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataGeneralGoSameAckFieldsTail`: the receive tail's ECN state
- `TcpLayerTopDataGeneralGoSameAckFieldsWalk`: the ACK check's ECN state and retransmission timer (EcnKeep through the same-ACK walk)
- `TcpLayerTopDataGeneralGoSameAckFieldsCut`: the handle_ece block, guard and cut, and SameAckFirst
- `TcpLayerTopDataGeneralGoSameAckFieldsRow`: the processed row's ECN state on the same-ACK slice
- `TcpLayerTopDataGeneralGoSameAckFieldsObservers`: reduction-offset, SYN and quiet-reaction observers over a same-ACK receive
- `TcpLayerTopDataGeneralGoSameAckFieldsSpec`: ecn_sync over a same-ACK receive and its quiet reaction
- `TcpLayerTopDataGeneralGoSameAckFieldsSlice`: ecn_sync on the same-ACK slice (slice, quiet and loss)
- `TcpLayerTopDataGeneralGoSameAckFieldsOwed`: owed_sync on the same-ACK slice
- `TcpLayerTopDataGeneralGoSameAckFieldsHost`: the same-ACK host step with the reaction the run records
-/

/-! # TcpLayerTopDataGeneralGoSameAckFields: the receive tail's ECN state -/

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

namespace TcpLayerTopDataGeneralGoSameAckFields

open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## The receive tail's ECN state -/

section Tail

open TcpLayerTopDataGeneralGo

open TcpLayerArrive (has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)

open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow)

open TcpLayerTopDataProcText

open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch

open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerSackInv (boardOf RunsInv)

open TcpLayerTopDataRunsMem (inBoard boardSeqs)

open TcpLayerTopDataGeneralGoHost

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The receive tail's ECN steps on the row `c` the ACK check left: `<CWR>`
clears `ece_owed` when ECN is on (`tailEcn`), and an IP CE mark sets it when
ECN is on. -/
def tailEcnCe (c : conn.Conn B E) (sg : arrive.Seg) (ce : Bool) : conn.EcnState :=
  if (ce && ecnOn c) = true then { tailEcn c sg with ece_owed := true } else tailEcn c sg

/-- The established pre-FIN receive tail keeps the agreement and the ECN
state the ACK check left, except for the `ece_owed` steps (`tailEcnCe`). -/
theorem go_slice_ecn_tail
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.agreed = c2.agreed ∧ c'.ecn = tailEcnCe c2 sg ce ∧
      (sg.text = 0#usize → c'.recv.next = c.recv.next) ∧
      (c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.next.val ≤ c.recv.edge.val ∧
        c'.recv.edge = c.recv.edge) ∧
      (TcpLayerArrive.KeptFin c → sg.text > 0#usize → c'.ack_owed = true) := by
  let view := fun x : conn.Conn B E => (x.agreed, x.ecn)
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
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  obtain ⟨-, -, hncl⟩ := htail hA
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
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, -⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have v3 : view c3 = view c2 := by
    dsimp only [view]
    rw [hc3eq]
  -- `note_timestamp`.
  have v4 : view c4 = view c3 := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
  have v42 : view c4 = view c2 := v4.trans v3
  have h4agr : c4.agreed = c2.agreed := (Prod.mk.inj v42).1
  have h4ecn : c4.ecn = c2.ecn := (Prod.mk.inj v42).2
  have htail4 : tailEcn c4 sg = tailEcn c2 sg := by
    unfold tailEcn; rw [h4agr, h4ecn]
  -- The ECN steps.
  have v5 : c5.agreed = c2.agreed ∧ c5.ecn = tailEcnCe c2 sg ce := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hA hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      refine ⟨h4agr, ?_⟩
      have hb : (ce && ecnOn c2) = true := by
        have h2 := hce.2
        rw [h4agr] at h2
        simp [ecnOn, hce.1, h2]
      unfold tailEcnCe
      simp only [hb, ↓reduceIte, htail4]
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
      refine ⟨h4agr, ?_⟩
      have hb : (ce && ecnOn c2) = false := by
        cases hc : ce
        · rfl
        · have := hoff hc
          rw [h4agr] at this
          simp [ecnOn, this]
      unfold tailEcnCe
      simp only [hb, Bool.false_eq_true, ↓reduceIte, htail4]
  -- The text stage.
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨heq, hge, hcap, e6, hnext, keptOwed, -⟩ :=
    go_text_stage lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
      (go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf hruns hroom hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
  have v6 : c6.agreed = c5.agreed ∧ c6.ecn = c5.ecn := by rw [heq]; exact ⟨rfl, rfl⟩
  obtain ⟨u, -, rfl⟩ := hncl (by rcases h6st.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
  exact ⟨v6.1.trans v5.1, v6.2.trans v5.2, hnext, ⟨hge, hcap, e6⟩, keptOwed⟩

#print axioms go_slice_ecn_tail

end Tail

end TcpLayerTopDataGeneralGoSameAckFields
