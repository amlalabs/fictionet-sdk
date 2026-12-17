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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageAny
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants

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

open TcpLayerTopInv


open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckFields

open TcpLayerArrive (ok_inj bind_ok_inv)

/-! ## The receive tail's ECN state -/

section Tail

open TcpLayerTopDataGeneralGo

open TcpLayerArrive (has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)

open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass zeroWindowAllow)

open TcpLayerTopDataProcText

open TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch

open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerSackInv (boardOf RunsInv)

open TcpLayerTopDataRunsMem (inBoard boardSeqs)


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
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.agreed = c2.agreed ∧ c'.ecn = tailEcnCe c2 sg ce ∧
      (sg.text = 0#usize → c'.recv.next = c.recv.next) ∧
      (c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.next.val ≤ c.recv.edge.val ∧
        c'.recv.edge = c.recv.edge) ∧
      (TcpLayerArrive.KeptFin c → sg.text > 0#usize → c'.ack_owed = true) := by
  let view := fun x : conn.Conn B E => (x.agreed, x.ecn)
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hpass, hAcc⟩ := go_checks_any lwB lwE env hseg hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass hsyn'
      hack' hgo
  have hA : isAcc = rxInWin c arv.segment := hAcc L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have h2recv : c2.recv = c.recv :=
    (hin hrangeInside).recv_kept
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
    rcases stage_ts_any hc4a hc4b with h43e | ⟨hs, -, hc4n⟩
    · rw [h43e]
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim)
      rw [hc4n] at hc4'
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
    rcases stage_ecn_any hc5a hc5b with ⟨-, hce1, hce2, hc5r⟩ | ⟨hoff, h54e⟩
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5r] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      refine ⟨h4agr, ?_⟩
      have hb : (ce && ecnOn c2) = true := by
        have h2 := hce2
        rw [h4agr] at h2
        simp [ecnOn, hce1, h2]
      unfold tailEcnCe
      simp only [hb, ↓reduceIte, htail4]
    · rw [h54e]
      refine ⟨h4agr, ?_⟩
      have hb : (ce && ecnOn c2) = false := by
        cases hc : ce
        · rfl
        · cases hI : isAcc
          · -- outside the window the run is taken with `ce = false`
            rcases hverd with hv | ⟨-, hcf, -⟩
            · rw [hA, rxInWin_of_accept hv] at hI; cases hI
            · rw [hcf] at hc; cases hc
          · have := hoff hI hc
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
  have hfin0 := TcpLayerTopDataGeneralGo.fin0_any hseg hfin
    (TcpLayerTopDataGeneralGo.go_tail_recv htail htailZ)
  obtain ⟨heq, hge, hcap, e6, hnext, keptOwed, -⟩ :=
    go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
      ((go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
      hwf hruns hroom hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
  have v6 : c6.agreed = c5.agreed ∧ c6.ecn = c5.ecn := by rw [heq]; exact ⟨rfl, rfl⟩
  obtain ⟨ao, at_, ow, rfl, hao⟩ : ∃ ao at_ ow, c' = { c6 with
      incarnation.ack_owed := ao, incarnation.recv_cold.invalid_ack_at := at_, owes := ow } ∧
      (c6.ack_owed = true → ao = true) := by
    have hcl6 : c6.state ≠ .Closed := by rcases h6st.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
    cases hin : rxInWin c arv.segment
    · obtain ⟨row, kept, -⟩ := (htailZ (hA.trans hin)).2.1 hcl6
      exact ⟨_, _, _, row, fun h => (kept h).1⟩
    · obtain ⟨u, -, hc'⟩ := (htail (hA.trans hin)).2.2 hcl6
      exact ⟨c6.ack_owed, _, c6.owes || tailOwes c6 u, hc', id⟩
  exact ⟨v6.1.trans v5.1, v6.2.trans v5.2, hnext, ⟨hge, hcap, e6⟩, fun k t => hao (keptOwed k t)⟩

#print axioms go_slice_ecn_tail

/-- `RowMatchesInc.unacked_rx_le` after the established pre-FIN receive tail and events `Y`
that are no arrivals: the tail moves RCV.NXT forward only and keeps the right edge
(`go_slice_ecn_tail`), and the arrival left RCV.NXT where the new row's receive state
puts it (`hrs`). -/
theorem go_slice_unacked_rx_le
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {x : Rx} {Y : List Event}
    (hY : ∀ r, Event.received r ∈ Y → False)
    (hrs : ∃ q, receiveState inc.agreed (inc.proto ++ [.received x] ++ Y) = some q ∧
      q.next = UInt32.ofNat c'.recv.next.val)
    (hnss' : c'.state ≠ .SynSent) :
    UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val inc.agreed
      (inc.proto ++ [.received x] ++ Y) := by
  obtain ⟨-, -, -, ⟨t_nx, -, t_ed⟩, -⟩ := go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have hwnd := env.wnd_le
  have hft := hest.hasFourTuple
  have hedv : c'.recv.edge.val = c.recv.edge.val := by rw [t_ed]
  exact unackedRxLe_arrival hm.unacked_rx_le (fun _ => hft) (fun h => absurd h hnss')
    (fun _ => ⟨rfl, t_nx, Nat.le_of_eq hedv⟩) x Y rfl hY (fun h => absurd h hnss')
    (fun _ _ => hrs)
    (fun _ => by have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl; omega)

#print axioms go_slice_unacked_rx_le

end Tail

end TcpLayerTopDataGeneralGoSameAckFields
