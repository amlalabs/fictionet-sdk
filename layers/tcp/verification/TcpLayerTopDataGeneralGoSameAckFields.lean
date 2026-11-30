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
    go_text_stage lwB lwE hm hest h5recv (by rw [h5st]; exact hest) stageRing stageRuns stageFin
      (go_stage_mask lwB lwE env hgo hc3 (hc4a hA) (fun hs => hc4b (fun _ => hs)) (hc5a hA) hc5b)
      hwf hruns hroom hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : c6.state = c.state := by rw [heq]; exact h5st
  have v6 : c6.agreed = c5.agreed ∧ c6.ecn = c5.ecn := by rw [heq]; exact ⟨rfl, rfl⟩
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh)
  exact ⟨v6.1.trans v5.1, v6.2.trans v5.2, hnext, ⟨hge, hcap, e6⟩, keptOwed⟩

#print axioms go_slice_ecn_tail

end Tail

/-! ## The ACK check's ECN state and retransmission timer -/

section Walk

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A step that keeps the ECN state, the retransmission timer and the agreement. -/
def EcnKeep (x d : conn.Conn B E) : Prop :=
  d.ecn = x.ecn ∧ d.timers.retransmit = x.timers.retransmit ∧ d.agreed = x.agreed

theorem EcnKeep.trans {x y z : conn.Conn B E} (h1 : EcnKeep x y) (h2 : EcnKeep y z) :
    EcnKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem EcnKeep.refl (x : conn.Conn B E) : EcnKeep x x := ⟨rfl, rfl, rfl⟩

/-- The SACK entry into fast recovery (RFC 6675 section 5) as a window
reduction under ECN (RFC 3168 section 6.1.2): the retransmission timer and the
agreement are kept, the ECN state takes the entry's marker
(`TcpLayerArrive.sackEntryEcn`: with ECN on, CWR owed and `reduced_until` at
SND.MAX), and the row moves from no recovery to fast recovery. -/
def EcnEntry (x d : conn.Conn B E) : Prop :=
  d.ecn = TcpLayerArrive.sackEntryEcn x.agreed.ecn x.ecn x.send.max ∧
  d.timers.retransmit = x.timers.retransmit ∧ d.agreed = x.agreed ∧
  x.congestion.recovery = .None ∧ d.congestion.recovery = .Fast

theorem EcnEntry.keep {x y z : conn.Conn B E} (h1 : EcnEntry x y) (h2 : EcnKeep y z)
    (hr : z.congestion.recovery = y.congestion.recovery) : EcnEntry x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2.1, h1.2.2.2.1, hr.trans h1.2.2.2.2⟩

theorem refresh_cold_mask_congestion {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    d.incarnation.congestion = x.incarnation.congestion := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]

theorem refresh_cold_mask_ecn {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : EcnKeep x d := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem sack_recovery_ecn {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) : EcnKeep x d := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem init_recovery_budget_ecn {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) :
    EcnKeep x d ∧ d.send.max = x.send.max := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fin_len⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem init_recovery_budget_congestion {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) :
    d.incarnation.congestion = x.incarnation.congestion := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fin_len⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]

theorem update_window_scaled_ecn {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) : EcnKeep x d := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩)

theorem zwp_acked_ecn {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : EcnKeep x d := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]; exact ⟨rfl, rfl, rfl⟩

theorem take_window_ecn {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) : EcnKeep x d := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_ecn hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨b1, b2, b3⟩ := zwp_acked_ecn h
      exact ⟨b1.trans a1.1, b2.trans a1.2.1, b3.trans a1.2.2⟩
    · rw [← ok_inj h]; exact ⟨a1.1, a1.2.1, a1.2.2⟩
  · rw [← ok_inj h]; exact ⟨a1.1, a1.2.1, a1.2.2⟩

/-- `duplicate` keeps the retransmission timer, the timer hold, `ece_owed`
and the agreement; it sets `cwr_owed` and `reduced_until = SND.MAX` only when
it starts fast retransmit with ECN on (RFC 3168 section 6.1.2), and keeps
the whole ECN state when it does not. -/
theorem duplicate_ecn {x d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : x.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    d.timers.retransmit = x.timers.retransmit ∧ d.ecn.timer_hold = x.ecn.timer_hold ∧
    d.ecn.ece_owed = x.ecn.ece_owed ∧ d.ecn.enabled = x.ecn.enabled ∧ d.agreed = x.agreed ∧
    ((x.has_rx_ack_window = true → x.last_rx_ack_window = window →
        ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard x.congestion x.send.una) → d.ecn = x.ecn) ∧
    (x.has_rx_ack_window = true → x.last_rx_ack_window = window →
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard x.congestion x.send.una →
      (x.agreed.ecn = .On → d.ecn.cwr_owed = true ∧ d.ecn.reduced_until = x.send.max) ∧
      (x.agreed.ecn = .Off → d.ecn = x.ecn)) := by
  let fast := match x.incarnation.congestion.recovery with | .Fast => true | _ => false
  have recoveryCase :
      (match x.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (x.incarnation.congestion.recovery, fast) := by
    unfold fast
    cases x.incarnation.congestion.recovery <;> rfl
  unfold arrive.Conn.duplicate at h
  have h := (congrArg (fun y => Std.bind y _) recoveryCase).symm.trans h
  simp only [bind_ok, uncurry_apply_pair] at h
  have unchanged :
      { x with incarnation.congestion.recovery := x.incarnation.congestion.recovery } = x := rfl
  rw [unchanged] at h
  obtain ⟨rounded, roundRun, h⟩ := bind_ok_inv h
  obtain ⟨count, rfl⟩ : ∃ count, rounded = { x with incarnation.send_cold.ep_seg_sent := count } := by
    cases hf : fast
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at roundRun
      exact ⟨x.incarnation.send_cold.ep_seg_sent, (ok_inj roundRun).symm⟩
    · simp only [hf, ↓reduceIte] at roundRun
      exact TcpLayerArrive.ep_round_check_result iR iM eR eM x rounded false roundRun
  by_cases hw : ((¬ x.incarnation.has_rx_ack_window) ||
      (x.incarnation.last_rx_ack_window != window)) = true
  · -- the window moved: only the SACK answer runs
    change (if ((¬ x.incarnation.has_rx_ack_window) ||
        (x.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at h
    simp only [hw, ↓reduceIte] at h
    have hk : EcnKeep x d := by
      obtain ⟨⟨r2, b2⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · have k := sack_recovery_ecn h; exact k
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨k2, by rw [k1], by rw [k1], by rw [k1], k3, fun _ => k1, fun hs hl _ => ?_⟩
    change x.incarnation.has_rx_ack_window = true at hs
    change x.incarnation.last_rx_ack_window = window at hl
    simp [hs, hl] at hw
  change (if ((¬ x.incarnation.has_rx_ack_window) ||
      (x.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at h
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
  have hhas : x.has_rx_ack_window = true := by
    cases hh : x.incarnation.has_rx_ack_window
    · simp [hh] at hw
    · exact hh
  have hlast : x.last_rx_ack_window = window := by
    by_contra hne
    apply hw
    change ¬ x.incarnation.last_rx_ack_window = window at hne
    simp [hne]
  obtain ⟨flight, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨r, wasFast⟩, hr, h⟩ := bind_ok_inv h
  have hrec : r = x.congestion.recovery :=
    (Prod.mk.inj (ok_inj (recoveryCase.symm.trans hr))).1.symm
  subst hrec
  obtain ⟨⟨sc, lossFlight⟩, hsc, h⟩ := bind_ok_inv h
  have hscv : sc = { x.incarnation.send_cold with ep_seg_sent := count } := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      exact (Prod.mk.inj (ok_inj hsc)).1.symm
    · exact (Prod.mk.inj (ok_inj hsc)).1.symm
  subst hscv
  obtain ⟨⟨cA, ccA, res⟩, hA, h⟩ := bind_ok_inv h
  have hcg : ({ x.congestion with recovery := x.congestion.recovery } : congestion.Congestion) =
      x.congestion := rfl
  -- the algorithm answers fast retransmit exactly on `DupFirstGuard`
  have hfirst : res = conn.Resend.First ↔
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard x.congestion x.send.una := by
    cases halg : x.settings.algorithm <;> rw [halg] at hA
    · obtain ⟨⟨c2, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have h2' : congestion.duplicate_ack x.congestion lossFlight x.send.una x.send.max =
          ok (c2, r1) := h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e4⟩ := e
      obtain ⟨c2', r1', hrun, -, -, -, -, -, hf, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec x.congestion lossFlight
          x.send.una x.send.max hmss
      rw [hrun] at h2'
      obtain ⟨-, h2b⟩ := Prod.mk.inj (ok_inj h2')
      rw [← e4, ← h2b]; exact hf
    · obtain ⟨⟨c2, cb, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have h2' : congestion.cubic_duplicate_ack x.congestion x.cc.cubic lossFlight x.send.una
          x.send.max = ok (c2, cb, r1) := h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, e4⟩ := e
      obtain ⟨c2', cb', r1', hrun, -, -, -, -, -, hf, -⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec x.congestion x.cc.cubic
          lossFlight x.send.una x.send.max hmss
      rw [hrun] at h2'
      have e' := ok_inj h2'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨-, -, h2c⟩ := e'
      rw [← e4, ← h2c]; exact hf
  -- the ECN-Echo minimum
  obtain ⟨cE, -, h⟩ := bind_ok_inv h
  -- Limited Transmit's credit
  obtain ⟨self2, grantRun, h⟩ := bind_ok_inv h
  have h2 : EcnKeep x self2 ∧ self2.send.max = x.send.max := by
    split at grantRun
    · unfold conn.Conn.end_limited_credit at grantRun
      rw [← ok_inj grantRun]
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    · obtain ⟨⟨sk, bk⟩, hsk, grantRun⟩ := bind_ok_inv grantRun
      have hskv : sk = x.incarnation.agreed.sack := by
        cases hk : x.incarnation.agreed.sack <;> rw [hk] at hsk <;>
          exact (Prod.mk.inj (ok_inj hsk)).1.symm
      subst hskv
      obtain ⟨_, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      simp only [uncurry_apply_pair] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨⟨h2e, h2r, h2a⟩, h2m⟩ := h2
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  -- the row after the fast retransmit step, before the SACK repair
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  have h1 : self1.timers.retransmit = x.timers.retransmit ∧
      self1.ecn.timer_hold = x.ecn.timer_hold ∧ self1.ecn.ece_owed = x.ecn.ece_owed ∧
      self1.ecn.enabled = x.ecn.enabled ∧ self1.agreed = x.agreed ∧
      (res ≠ conn.Resend.First → self1.ecn = x.ecn) ∧
      (res = conn.Resend.First →
        (x.agreed.ecn = .On → self1.ecn.cwr_owed = true ∧ self1.ecn.reduced_until = x.send.max) ∧
        (x.agreed.ecn = .Off → self1.ecn = x.ecn)) := by
    split at hs1
    · rename_i hbt
      have hF : res = conn.Resend.First := by
        cases res with
        | No => have := ok_inj hb; subst this; cases hbt
        | First => rfl
        | Lost => have := ok_inj hb; subst this; cases hbt
      obtain ⟨cleared, clearRun, hs1⟩ := bind_ok_inv hs1
      have clearKeep : EcnKeep self2 cleared ∧ cleared.send.max = self2.send.max := by
        unfold conn.Conn.clear_limited_transmit at clearRun
        simp only [lift, bind_ok] at clearRun
        split at clearRun <;> rw [← ok_inj clearRun] <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      obtain ⟨s4, hs4, hs1⟩ := bind_ok_inv hs1
      have hB4 : EcnKeep cleared s4 ∧ s4.send.max = cleared.send.max := by
        split at hs4
        · rw [← ok_inj hs4]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        · have k := init_recovery_budget_ecn hs4; exact k
      obtain ⟨s5, hs5, hs1⟩ := bind_ok_inv hs1
      have hB5 : EcnKeep s4 s5 ∧ s5.send.max = s4.send.max := by
        split at hs5
        · rw [← ok_inj hs5]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        · unfold arrive.Conn.cap_successive_loss at hs5
          split at hs5
          · rw [← ok_inj hs5]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
          · iterate 6 (obtain ⟨_, _, hs5⟩ := bind_ok_inv hs5)
            rw [← ok_inj hs5]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      obtain ⟨s6, hs6, hs1⟩ := bind_ok_inv hs1
      have hB6 : EcnKeep s5 s6 ∧ s6.send.max = s5.send.max := by
        split at hs6
        · iterate 3 (obtain ⟨_, _, hs6⟩ := bind_ok_inv hs6)
          rw [← ok_inj hs6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        · rw [← ok_inj hs6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      have hB : EcnKeep x s6 ∧ s6.send.max = x.send.max :=
        ⟨EcnKeep.trans (⟨h2e, h2r, h2a⟩ : EcnKeep x self2)
            (clearKeep.1.trans (hB4.1.trans (hB5.1.trans hB6.1))),
          hB6.2.trans (hB5.2.trans (hB4.2.trans (clearKeep.2.trans h2m)))⟩
      obtain ⟨⟨hBe, hBr, hBa⟩, hBm⟩ := hB
      obtain ⟨⟨e, b1'⟩, he, hs1⟩ := bind_ok_inv hs1
      have hee : e = s6.agreed.ecn ∧ (b1' = true ↔ s6.agreed.ecn = .On) := by
        cases hk : s6.agreed.ecn <;> rw [hk] at he <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he) <;> simp
      obtain ⟨⟨s', es⟩, hes, hs1⟩ := bind_ok_inv hs1
      obtain ⟨k1, k2, k3⟩ := refresh_cold_mask_ecn (iR := iR) (iM := iM) (eR := eR) (eM := eM) hs1
      rw [k1, k2, k3]
      rw [hee.1]
      have hesv : (b1' = true → es = { s6.ecn with cwr_owed := true, reduced_until := s6.send.max }) ∧
          (b1' = false → es = s6.ecn) := by
        split at hes
        · rename_i hb1
          exact ⟨fun _ => (Prod.mk.inj (ok_inj hes)).2.symm, fun hf => by rw [hf] at hb1; cases hb1⟩
        · rename_i hb1
          refine ⟨fun ht => by rw [ht] at hb1; exact absurd rfl hb1, fun _ => ?_⟩
          exact (Prod.mk.inj (ok_inj hes)).2.symm
      have hagr : ({ s6.agreed with ecn := s6.agreed.ecn } : conn.Agreed) = x.agreed := by
        rw [hBa]
      refine ⟨hBr, ?_, ?_, ?_, hagr, fun hn => absurd hF hn, fun _ => ⟨fun hon => ?_, fun hoff => ?_⟩⟩
      · cases hb1 : b1'
        · rw [hesv.2 hb1, hBe]
        · rw [hesv.1 hb1, hBe]
      · cases hb1 : b1'
        · rw [hesv.2 hb1, hBe]
        · rw [hesv.1 hb1, hBe]
      · cases hb1 : b1'
        · rw [hesv.2 hb1, hBe]
        · rw [hesv.1 hb1, hBe]
      · have hb1 : b1' = true := hee.2.mpr (by rw [hBa]; exact hon)
        rw [hesv.1 hb1, hBm]
        exact ⟨rfl, rfl⟩
      · have hb1 : b1' = false := by
          cases hk : b1'
          · rfl
          · have := hee.2.mp hk; rw [hBa, hoff] at this; cases this
        rw [hesv.2 hb1, hBe]
    · rename_i hbf
      have hnF : res ≠ conn.Resend.First := by
        intro hF; subst hF; have := ok_inj hb; subst this; exact hbf rfl
      rw [← ok_inj hs1]
      exact ⟨h2r, by rw [h2e], by rw [h2e], by rw [h2e], h2a, fun _ => h2e, fun hF => absurd hF hnF⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  -- the SACK repair keeps it
  have hk : EcnKeep self1 d := by
    obtain ⟨⟨r1, b1⟩, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨r2, b2⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · have k := sack_recovery_ecn h; exact k
    · rw [← ok_inj h]; exact EcnKeep.refl _
  obtain ⟨k1, k2, k3⟩ := hk
  refine ⟨k2.trans g1, by rw [k1]; exact g2, by rw [k1]; exact g3, by rw [k1]; exact g4,
    k3.trans g5, fun hq => ?_, fun _ _ hg => ?_⟩
  · rw [k1]; exact g6 (fun hF => hq hhas hlast (hfirst.mp hF))
  · rw [k1]; exact g7 (hfirst.mpr hg)

#print axioms duplicate_ecn

/-- `after_ack` on an ESTABLISHED row returns the row unchanged. -/
theorem after_ack_established {x d : conn.Conn B E} {st : arrive.Step}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) (hst : x.state = .Established) :
    d = x := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨-, -, -, other⟩ := hfa hf
    exact (other (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)).2
  · exact (hnot hf).2

/-- `after_ack` returning `.Go` keeps the ECN state, the retransmission timer and
the agreement, unless a CLOSING row enters TIME-WAIT (its timers are cleared);
the LAST-ACK close returns `.Drop`. -/
theorem after_ack_go_ecn {x d : conn.Conn B E}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (.Go, d)) :
    EcnKeep x d ∨ (x.state = .Closing ∧ d.state = .TimeWait) := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨hstep, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨finWait, closing, lastAck, other⟩ := hfa hf
    by_cases isFinWait : x.state = .FinWait1
    · obtain ⟨_, off, on⟩ := finWait isFinWait
      cases idle : x.incarnation.idle with
      | Off => rw [off idle]; exact Or.inl ⟨rfl, rfl, rfl⟩
      | On =>
        obtain ⟨_, _, rfl, _, _⟩ := on idle
        exact Or.inl ⟨rfl, rfl, rfl⟩
    · by_cases isClosing : x.state = .Closing
      · obtain ⟨_, _, rfl, _⟩ := closing isClosing
        exact Or.inr ⟨isClosing, rfl⟩
      · by_cases isLastAck : x.state = .LastAck
        · have hdrop := (lastAck isLastAck).1
          rw [hstep] at hdrop
          cases hdrop
        · rw [(other isFinWait isClosing isLastAck).2]
          exact Or.inl (EcnKeep.refl _)
  · rw [(hnot hf).2]
    exact Or.inl (EcnKeep.refl _)

/-- The SACK entry into fast recovery keeps the state, and either keeps the row
(no entry), or enters
(`EcnEntry`): a row with no recovery moves to fast recovery and, with ECN on,
owes CWR with `reduced_until` at SND.MAX (RFC 3168 section 6.1.2). -/
theorem enter_sack_recovery_ecn {x d : conn.Conn B E} {ece : Bool}
    {ended : Bool} (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece ended = ok d) :
    (d = x ∨ EcnEntry x d) ∧ d.state = x.state := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i hb
    have hnone : x.incarnation.congestion.recovery = .None := by
      revert hrb
      cases x.incarnation.congestion.recovery <;> intro hrb
      · rfl
      all_goals
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        cases hb
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨Or.inl rfl, rfl⟩
    split at h
    · rw [← ok_inj h]; exact ⟨Or.inl rfl, rfl⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [← ok_inj h]; exact ⟨Or.inl rfl, rfl⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
    have k1 : EcnKeep x s1 ∧ s1.state = x.state := by
      unfold arrive.Conn.cap_successive_loss at hs1
      split at hs1
      · rw [← ok_inj hs1]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · iterate 6 (obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1)
        rw [← ok_inj hs1]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have k2 : EcnKeep s1 s2 ∧ s2.state = s1.state := by
      split at hs2
      · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
        rw [← ok_inj hs2]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · rw [← ok_inj hs2]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
    have k3 : EcnKeep s2 s3 ∧ s3.state = s2.state := by
      unfold conn.Conn.clear_limited_transmit at hs3
      simp only [lift, bind_ok] at hs3
      split at hs3 <;> rw [← ok_inj hs3] <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
    have k4 := (init_recovery_budget_ecn hs4).1
    have c4 := init_recovery_budget_congestion hs4
    have s4st := (TcpLayerArrive.init_recovery_budget_frame iR iM eR eM _ _ _ _ _ hs4).2.1
    replace h :=
      (TcpLayerArrive.sack_entry_refresh iR iM eR eM s4 x.incarnation.send.max).symm.trans h
    have k5 := refresh_cold_mask_ecn (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
    have c5 := refresh_cold_mask_congestion (iR := iR) (iM := iM) (eR := eR) (eM := eM) h
    have s5st := (TcpLayerArrive.refresh_cold_mask_frame iR iM eR eM _ _ h).2.1
    have k03 : EcnKeep x s4 :=
      k1.1.trans (k2.1.trans (k3.1.trans (EcnKeep.trans ⟨rfl, rfl, rfl⟩ k4)))
    have qa : s4.incarnation.agreed = x.incarnation.agreed := k03.2.2
    have qe : s4.incarnation.ecn = x.incarnation.ecn := k03.1
    refine ⟨Or.inr ⟨k5.1.trans ?_, k5.2.1.trans k03.2.1, k5.2.2.trans k03.2.2, hnone, ?_⟩,
      s5st.trans (s4st.trans (k3.2.trans (k2.2.trans k1.2)))⟩
    · change TcpLayerArrive.sackEntryEcn s4.incarnation.agreed.ecn s4.incarnation.ecn
          x.incarnation.send.max =
        TcpLayerArrive.sackEntryEcn x.incarnation.agreed.ecn x.incarnation.ecn
          x.incarnation.send.max
      rw [qa, qe]
    · show d.incarnation.congestion.recovery = .Fast
      rw [c5]
      show s4.incarnation.congestion.recovery = .Fast
      rw [c4]
  · rw [← ok_inj h]; exact ⟨Or.inl rfl, rfl⟩

/-- The ACK check on an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT,
CLOSING or LAST-ACK row whose SEG.ACK (lifted to `a`) does not pass SND.UNA
(the same ACK or an old one), split at `handle_ece` and `duplicate`, for the ECN state and the
retransmission timer: `self1` is the row after the SACK step (ECN state,
timers, congestion state, SND.UNA, SND.MAX, clock, RTT state and agreed ECN
of `c`), `self2` is `handle_ece`'s row when ECN is on and the segment carries
ECN-Echo and `self1` otherwise, `self3` is `duplicate`'s row on a segment it
handles (only at `a = SND.UNA`) and `self2` otherwise, and the returned row
keeps `self3`'s ECN state, retransmission timer and agreement, unless a
CLOSING row enters TIME-WAIT (`after_ack_go_ecn`). Read from the translated
`arrive_ack_with`. -/
theorem same_ack_ecn_walk (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val) :
    ∃ (self1 self2 self3 : conn.Conn B E) (ece newSack : Bool),
      self1.ecn = c.ecn ∧ self1.timers = c.timers ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧
        self1.send.fin = c.send.fin ∧ self1.now = c.now ∧
      self1.rtt = c.rtt ∧ self1.agreed.ecn = c.agreed.ecn ∧
      (ecnOn c && ((seg.flags &&& arrive.ECE) != 0#u8)) = ece ∧
      (ece = true → arrive.Conn.handle_ece iR iM eR eM self1 = ok self2) ∧
      (ece = false → self2 = self1) ∧
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      self2.send.una = c.send.una ∧ self2.send.max = c.send.max ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.agreed.ecn = c.agreed.ecn ∧
      (a = c.send.una → (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val) →
        arrive.Conn.duplicate iR iM eR eM self2 seg.window ece newSack = ok self3) ∧
      ((a = c.send.una → ¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val)) → self3 = self2) ∧
      (((EcnKeep self3 c2 ∧ c2.congestion = self3.congestion) ∨ EcnEntry self3 c2) ∨
        (c.state = .Closing ∧ c2.state = .TimeWait)) ∧
      (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ self2.timers.retransmit.val) ∧
      (c2.state ≠ .TimeWait → c2.congestion.recovery ≠ self3.congestion.recovery →
        EcnEntry self3 c2) := by
  have hopen' : c.incarnation.state = .Established ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .FinWait2 ∨ c.incarnation.state = .CloseWait ∨
      c.incarnation.state = .Closing ∨ c.incarnation.state = .LastAck := hopen
  -- SEG.ACK does not pass SND.UNA
  have hna : ¬ (c.incarnation.send.una < a) := fun h =>
    absurd (show c.send.una.val < a.val from h) (Nat.not_lt.mpr hle)
  have hna2 : ¬ (c.send.una < a) := hna
  -- one run of the proof per state; each reduces the state matches the same way
  rcases hopen' with h | h | h | h | h | h
  all_goals
    unfold arrive.Conn.arrive_ack_with at hgo
    rw [hlift, bind_ok] at hgo
    obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
    split at hgo
    · cases (Prod.mk.inj (ok_inj hgo)).1
    -- the state match: not SYN-RECEIVED, so the row keeps its own state
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or, hna, decide_false, Bool.and_false] at hgo
    rw [← h] at hgo
    have hc : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
    rw [hc] at hgo
    unfold arrive.Conn.accept_ack at hgo
    obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
    -- the TIME-WAIT match: not TIME-WAIT
    rw [h] at hgo
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
    rw [← h] at hgo
    obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
    have hs1e : s1 = c.agreed.sack := by
      cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
    subst hs1e
    obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
    simp only [uncurry_apply_pair] at hgo
    have hself1 : self1.ecn = c.ecn ∧ self1.timers = c.timers ∧ self1.congestion = c.congestion ∧
        self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧
        self1.send.fin = c.send.fin ∧ self1.now = c.now ∧
        self1.rtt = c.rtt ∧ self1.agreed.ecn = c.agreed.ecn ∧ self1.cc = c.cc ∧
        self1.state = c.state ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
        self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.iss = c.send.iss := by
      split at h1
      · obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
        obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
          TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
            ({ c with
                incarnation.state := c.incarnation.state,
                incarnation.agreed := { c.agreed with sack := c.agreed.sack },
                incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
            sack sack_len _ hsacked hlim
        rw [hrun] at hing
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨ecnKept, timersKept, congestionKept, unaKept, maxKept, finKept, clockKept,
      rttKept, agreementKept, controllerKept, stateKept, hasWindowKept, lastWindowKept, issKept⟩ := hself1
    obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
    have hee : e = self1.agreed.ecn ∧ (b2 = true ↔ self1.agreed.ecn = .On) := by
      cases hk : self1.agreed.ecn <;> rw [hk] at he <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj he) <;> simp
    obtain ⟨hee1, hee2⟩ := hee
    subst hee1
    have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
        conn.Conn B E) = self1 := rfl
    obtain ⟨b3, hb3, hgo⟩ := bind_ok_inv hgo
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at hb3
    have hb3e := (ok_inj hb3).symm
    subst hb3e
    have hece : (ecnOn c && ((seg.flags &&& arrive.ECE) != 0#u8)) = (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) := by
      congr 1
      cases hk : b2
      · cases hc' : c.agreed.ecn
        · simp [ecnOn, hc']
        · exfalso
          have := hee2.mpr (by rw [agreementKept, hc'])
          rw [hk] at this; cases this
      · have := hee2.mp hk
        rw [agreementKept] at this
        simp [ecnOn, this]
    obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
    rw [hs1eta] at h2
    have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
      rw [congestionKept, controllerKept]; exact hwf
    have hself2 : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
        self2.send.una = c.send.una ∧ self2.send.max = c.send.max ∧ self2.state = c.state ∧
        self2.has_rx_ack_window = c.has_rx_ack_window ∧
        self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.agreed.ecn = c.agreed.ecn ∧
        self2.send.iss = c.send.iss ∧
        (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ self2.timers.retransmit.val) := by
      split at h2
      · obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, -, -, -, -, -, -, -, -, -, mono, hframe⟩ :=
          TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
        rw [hrun] at h2
        have hs2 := ok_inj h2
        subst hs2
        have h1c : self1.incarnation.congestion = c.congestion := congestionKept
        rw [h1c] at hframe
        refine ⟨hframe, unaKept, maxKept, stateKept,
          hasWindowKept, lastWindowKept, agreementKept, issKept, ?_⟩
        intro held
        have held1 : self1.incarnation.ecn.timer_hold = true := by
          change self1.ecn.timer_hold = true
          rw [ecnKept]; exact held
        have bound := mono (Or.inr held1)
        change self1.timers.retransmit.val ≤ tm.retransmit.val at bound
        rw [timersKept] at bound
        exact bound
      · rw [← ok_inj h2]
        refine ⟨(show self1.incarnation.congestion = c.congestion from congestionKept) ▸
            ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl⟩,
          unaKept, maxKept, stateKept,
          hasWindowKept, lastWindowKept, agreementKept, issKept, ?_⟩
        intro _
        rw [timersKept]
    obtain ⟨hframe, huna, hmax, hst2, hhas, hlast, hagr2, hiss, heldMono⟩ := hself2
    have hcall : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true →
        arrive.Conn.handle_ece iR iM eR eM self1 = ok self2 := by
      intro ht
      simpa only [ht, ↓reduceIte] using h2
    have hskip : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = false → self2 = self1 := by
      intro hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h2
      exact (ok_inj h2).symm
    obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
    have hnoadv : ((self2.send.una < a) && (a <= self2.send.max)) = false := by
      rw [huna]
      simp only [hna2, decide_false, Bool.false_and]
    rw [hnoadv] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
      bind_ok] at h3
    have hst3 : self3.state = c.state := by
      split at h3
      · exact (TcpLayerArrive.duplicate_frame iR iM eR eM _ _ _ _ _ h3).2.1.trans hst2
      · rw [← ok_inj h3]; exact hst2
    -- the rest of the ACK check keeps the ECN state, the retransmission timer and the agreement,
    -- apart from the SACK entry's marker; without the entry the congestion state is as the row left it
    have hrest : (((EcnKeep self3 c2 ∧ c2.congestion = self3.congestion) ∨
        EcnEntry self3 c2) ∨ (c.state = .Closing ∧ c2.state = .TimeWait)) ∧
        (c2.state ≠ .TimeWait → c2.congestion.recovery ≠ self3.congestion.recovery →
          EcnEntry self3 c2) := by
      obtain ⟨self9, h9, hgo⟩ := bind_ok_inv hgo
      have e9 : (self9 = self3 ∨ EcnEntry self3 self9) ∧ self9.state = self3.state := by
        split at h9
        · split at h9
          · split at h9
            · exact enter_sack_recovery_ecn h9
            · rw [← ok_inj h9]; exact ⟨Or.inl rfl, rfl⟩
          · rw [← ok_inj h9]; exact ⟨Or.inl rfl, rfl⟩
        · rw [← ok_inj h9]; exact ⟨Or.inl rfl, rfl⟩
      have hst9 : self9.state = c.state := e9.2.trans hst3
      obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
      have s4 : self4.state = c.state := by
        split at h4
        · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
          exact (TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1.trans hst9
        · rw [← ok_inj h4]; exact hst9
      have e4 : EcnKeep self9 self4 := by
        split at h4
        · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
          obtain ⟨a1, a2, a3⟩ := take_window_ecn h4
          exact ⟨a1, a2, a3⟩
        · rw [← ok_inj h4]; exact ⟨rfl, rfl, rfl⟩
      have c4 : self4.congestion = self9.congestion := by
        split at h4
        · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
          exact (TcpLayerTopDataGeneralGoReactCong.take_window_cong h4).1
        · rw [← ok_inj h4]
      obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
      have e5 : EcnKeep self4 self5 := by
        split at h5
        · exact zwp_acked_ecn h5
        · rw [← ok_inj h5]; exact EcnKeep.refl _
      have c5 : self5.congestion = self4.congestion := by
        split at h5
        · exact (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong h5).1
        · rw [← ok_inj h5]
      obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
      obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
      have e6 : EcnKeep self5 self6 ∧ self6.state = self5.state ∧
          self6.congestion = self5.congestion := by
        split at h6
        · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
          rw [hrun] at h6
          rw [← ok_inj h6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
        · rw [← ok_inj h6]; exact ⟨EcnKeep.refl _, rfl, rfl⟩
      have s5 : self5.state = c.state := by
        split at h5
        · exact (TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1.trans s4
        · rw [← ok_inj h5]; exact s4
      have rcc : c2.congestion = self9.congestion := by
        rw [(TcpLayerTopDataGeneralGoReactCong.after_ack_cong hgo).1, e6.2.2, c5, c4]
      have rc : c2.congestion.recovery = self9.congestion.recovery :=
        congrArg congestion.Congestion.recovery rcc
      rcases after_ack_go_ecn hgo with hk | ⟨hcl, htw⟩
      · have k96 : EcnKeep self9 c2 := ((e4.trans e5).trans e6.1).trans hk
        rcases e9.1 with k | k
        · exact ⟨Or.inl (Or.inl ⟨k ▸ k96, rcc.trans (congrArg (·.congestion) k)⟩),
            fun _ hne => absurd (rc.trans (congrArg (·.congestion.recovery) k)) hne⟩
        · exact ⟨Or.inl (Or.inr (k.keep k96 rc)), fun _ _ => k.keep k96 rc⟩
      · exact ⟨Or.inr ⟨(e6.2.1.trans s5).symm.trans hcl, htw⟩, fun hntw => absurd htw hntw⟩
    rw [hece]
    by_cases hd : (((((a = self2.send.una) && (seg.text = 0#usize)) &&
        (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
        (self2.send.una > self2.send.iss)) = true
    · simp only [hd, ↓reduceIte] at h3
      refine ⟨self1, self2, self3, _, newSack, ecnKept, timersKept, congestionKept, unaKept,
        maxKept, finKept, clockKept, rttKept,
        agreementKept, rfl,
        hcall, hskip, hframe, huna, hmax, hhas, hlast, hagr2, fun _ _ => h3, fun hA => ?_, hrest.1, heldMono,
        hrest.2⟩
      exfalso
      have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
      apply hA (hdv.1.1.1.1.trans huna)
      refine ⟨hdv.1.1.1.2, ?_, ?_, ?_⟩
      · cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      · have := hdv.1.2; rw [hmax, huna] at this; exact this
      · have := hdv.2; rw [hiss, huna] at this; exact this
    · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h3
      have h3e := ok_inj h3
      refine ⟨self1, self2, self3, _, newSack, ecnKept, timersKept, congestionKept, unaKept,
        maxKept, finKept, clockKept, rttKept,
        agreementKept, rfl,
        hcall, hskip, hframe, huna, hmax, hhas, hlast, hagr2, fun ha hA => ?_, fun _ => h3e.symm,
        hrest.1, heldMono, hrest.2⟩
      exfalso; apply hd
      obtain ⟨ht, hf, hfl, issued⟩ := hA
      simp only [Bool.and_eq_true, decide_eq_true_eq, huna, hmax, hiss, ht, hf, ha]
      exact ⟨⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩, issued⟩

#print axioms same_ack_ecn_walk

open TcpLayerTopCloseArriveAckSpec (handle_ece_hold EcnHoldSource)

/-- An ECE receive creates a saturated pacing timer only from a bounded
allocation, or retains an existing saturated hold. -/
theorem handle_ece_hold_clock {x d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (wellFormed : CongestionWf x.congestion x.cc.cubic)
    (rtoBound : x.rtt.rto.val ≤ 60000) {beforeClock afterClock : U64}
    (prior : EcnHoldClock x beforeClock)
    (clockMono : beforeClock.val ≤ afterClock.val)
    (rowClock : x.now.val ≤ afterClock.val) : EcnHoldClock d afterClock := by
  have state : d.state = x.state := by
    obtain ⟨_, _, _, _, _, chosen, _⟩ :=
      TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM x wellFormed
    rw [run] at chosen
    obtain rfl := ok_inj chosen
    rfl
  intro four live held far
  rcases TcpLayerTopCloseArriveAckSpec.handle_ece_hold_source run wellFormed held far with
    ⟨oldHeld, oldFar⟩ | allocated
  · exact (prior (state ▸ four) (state ▸ live) oldHeld oldFar).trans clockMono
  · exact (TcpLayerTopDataGeneralGo.rto_deadline_near_max rtoBound allocated).trans rowClock

#print axioms handle_ece_hold

end Walk

/-! ## The processed row's ECN state on the same-ACK slice -/

section Row

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoHost
open TcpLayerSackInv (RunsInv)
open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- ECN is on and the segment carries ECN-Echo: the ACK check calls `handle_ece`. -/
def eceBlock (c : conn.Conn B E) (sg : arrive.Seg) : Bool :=
  ecnOn c && ((sg.flags &&& arrive.ECE) != 0#u8)

/-- `handle_ece`'s guard: the window of the last reduction is not yet acknowledged,
or nothing new was sent since (RFC 3168 section 6.1.2). -/
def eceGuard (c : conn.Conn B E) : Prop :=
  c.send.una.val < c.ecn.reduced_until.val ∨
    (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val

/-- `handle_ece` reduces: ECN-Echo on, the guard fails. -/
def eceCut (c : conn.Conn B E) (sg : arrive.Seg) : Prop := eceBlock c sg = true ∧ ¬ eceGuard c

instance (c : conn.Conn B E) (sg : arrive.Seg) : Decidable (eceCut c sg) := by
  unfold eceCut eceGuard; infer_instance

/-- The arrival starts fast retransmit (`hthird` of the third-duplicate host step). -/
def SameAckFirst (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
    DuplicateFirstGuard c sg.window ∧ c.send.iss.val < c.send.una.val

theorem tailEcnCe_cwr (c : conn.Conn B E) (sg : arrive.Seg) (ce : Bool) :
    (tailEcnCe c sg ce).cwr_owed = c.ecn.cwr_owed ∧
    (tailEcnCe c sg ce).reduced_until = c.ecn.reduced_until ∧
    (tailEcnCe c sg ce).timer_hold = c.ecn.timer_hold ∧
    (tailEcnCe c sg ce).ece_owed =
      (if (ce && ecnOn c) = true then true
       else if (ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) := by
  unfold tailEcnCe tailEcn
  by_cases h1 : (ce && ecnOn c) = true <;>
    by_cases h2 : (ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true <;>
    simp [h1, h2]

/-- The ECN state and retransmission timer after the ACK check's `handle_ece`
step (RFC 3168 section 6.1.2), on the row `s1` that `same_ack_ecn_walk` reads
after the SACK step: it keeps the old row's ECN state, timers, congestion
state, SND.UNA, SND.MAX, clock and RTT state. -/
theorem same_ack_handle_ece {c s1 s2 : conn.Conn B E} {sg : arrive.Seg} {ece : Bool}
    (e1ecn : s1.ecn = c.ecn) (e1tim : s1.timers = c.timers) (e1cong : s1.congestion = c.congestion)
    (e1una : s1.send.una = c.send.una) (e1max : s1.send.max = c.send.max)
    (e1fin : s1.send.fin = c.send.fin) (e1now : s1.now = c.now)
    (e1rtt : s1.rtt = c.rtt)
    (hecev : (ecnOn c && ((sg.flags &&& arrive.ECE) != 0#u8)) = ece)
    (hcall : ece = true → arrive.Conn.handle_ece iR iM eR eM s1 = ok s2)
    (hskip : ece = false → s2 = s1) :
  (eceCut c sg → s2.ecn.cwr_owed = true ∧
      s2.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) ∧
    (¬ eceCut c sg → s2.ecn = c.ecn ∧ s2.timers.retransmit = c.timers.retransmit) ∧
    s2.ecn.ece_owed = c.ecn.ece_owed ∧
    (c.ecn.timer_hold = true → s2.ecn.timer_hold = true) ∧
    (s2.ecn.timer_hold = true → c.ecn.timer_hold = true ∨
      (eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val)) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
      s2.ecn.timer_hold = true ∧
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val ≤
        s2.timers.retransmit.val ∧
      (c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false →
        s2.timers.retransmit =
          core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c))) := by
  -- `handle_ece` on `s1`
  have hrto : TcpLayerTopCloseSpec.connRtoU64 s1 = TcpLayerTopCloseSpec.connRtoU64 c := by
    unfold TcpLayerTopCloseSpec.connRtoU64; rw [e1rtt]
  have hguard1 : (s1.send.una.val < s1.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd s1.send).val ≤ s1.ecn.reduced_until.val) ↔ eceGuard c := by
    unfold eceGuard
    rw [e1una, e1ecn, TcpLayerTier1.eceDataEnd_congr e1fin e1max]
  have hece_c : eceBlock c sg = ece := hecev
  cases hb : ece
  · have hs := hskip hb
    subst hs
    have hnc : ¬ eceCut c sg := fun hc => by
      have := hece_c.symm.trans hc.1; rw [hb] at this; cases this
    refine ⟨fun hc => absurd hc hnc, fun _ => ⟨e1ecn, by rw [e1tim]⟩, by rw [e1ecn],
      fun h => by rw [e1ecn]; exact h, fun h => Or.inl (by rw [← e1ecn]; exact h),
      fun hc => absurd hc hnc⟩
  · have hh := hcall hb
    obtain ⟨rg, rc⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM s1 s2 hh
    obtain ⟨ho1, ho2, ho3⟩ := TcpLayerTopCloseArriveAckSpec.handle_ece_hold hh
    have hbc : eceBlock c sg = true := by rw [hece_c, hb]
    refine ⟨fun hc => ?_, fun hnc => ?_, by rw [ho1, e1ecn], fun h => ho2 (by rw [e1ecn]; exact h),
      fun h => ?_, fun hc hfl1 => ?_⟩
    · have hng : ¬ (s1.send.una.val < s1.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd s1.send).val ≤ s1.ecn.reduced_until.val) := fun g => hc.2 (hguard1.mp g)
      obtain ⟨r1, r2, -⟩ := rc
        (Nat.le_of_not_gt fun h => hng (Or.inl h))
        (Nat.lt_of_not_ge fun h => hng (Or.inr h))
      exact ⟨r1, r2.trans (TcpLayerTier1.eceDataEnd_congr e1fin e1max)⟩
    · have hg : eceGuard c := by
        by_contra hng; exact hnc ⟨hbc, hng⟩
      have := rg (hguard1.mpr hg)
      subst this
      exact ⟨e1ecn, by rw [e1tim]⟩
    · rcases ho3 h with h1 | ⟨hng, hcw⟩
      · exact Or.inl (by rw [← e1ecn]; exact h1)
      · exact Or.inr ⟨⟨hbc, fun g => hng (hguard1.mpr g)⟩, by rw [← e1cong]; exact hcw⟩
    · have hng : ¬ (s1.send.una.val < s1.ecn.reduced_until.val ∨
          (TcpLayerTier1.eceDataEnd s1.send).val ≤ s1.ecn.reduced_until.val) := fun g => hc.2 (hguard1.mp g)
      obtain ⟨-, -, hfloor, -⟩ := rc
        (Nat.le_of_not_gt fun h => hng (Or.inl h))
        (Nat.lt_of_not_ge fun h => hng (Or.inr h))
      obtain ⟨hhold, rto, hrto1, hset, hkeep⟩ := hfloor
        (by rw [show s1.incarnation.congestion = c.congestion from e1cong]; exact hfl1)
      rw [TcpLayerTopCloseSpec.rto_ms_spec] at hrto1
      have hrv := (TcpLayerArrive.ok_inj hrto1).symm
      rw [hrv, hrto, e1now] at hset hkeep
      rw [show s1.incarnation.timers = c.incarnation.timers from e1tim,
        show s1.incarnation.ecn = c.incarnation.ecn from e1ecn] at hset hkeep
      refine ⟨hhold, ?_, fun hfar => (hset (Or.inl hfar)).1⟩
      by_cases start : c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false
      · rw [(hset (Or.inl start)).1]
      · by_cases later : (core.num.U64.saturating_add c.now
            (TcpLayerTopCloseSpec.connRtoU64 c)).val > c.timers.retransmit.val
        · rw [(hset (Or.inr later)).1]
        · have running : c.timers.retransmit ≠ seq.FAR ∨ c.ecn.timer_hold = true := by
            by_cases far : c.timers.retransmit = seq.FAR
            · right
              cases held : c.ecn.timer_hold with
              | false => exact (start ⟨far, held⟩).elim
              | true => rfl
            · exact Or.inl far
          have bound := Nat.le_of_not_gt later
          have kept := hkeep running bound
          show _ ≤ s2.incarnation.timers.retransmit.val
          rw [kept]; exact bound

#print axioms same_ack_handle_ece

/-- Without a cut (`eceCut`), `handle_ece` (skipped, or its guard in force) keeps the congestion
state the SACK step left, which is the old row's. -/
theorem same_ack_handle_ece_cong {c s1 s2 : conn.Conn B E} {sg : arrive.Seg} {ece : Bool}
    (e1ecn : s1.ecn = c.ecn) (e1cong : s1.congestion = c.congestion)
    (e1una : s1.send.una = c.send.una) (e1max : s1.send.max = c.send.max)
    (e1fin : s1.send.fin = c.send.fin)
    (hecev : (ecnOn c && ((sg.flags &&& arrive.ECE) != 0#u8)) = ece)
    (hcall : ece = true → arrive.Conn.handle_ece iR iM eR eM s1 = ok s2)
    (hskip : ece = false → s2 = s1) (hnc : ¬ eceCut c sg) :
    s2.congestion = c.congestion := by
  have hguard1 : (s1.send.una.val < s1.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd s1.send).val ≤ s1.ecn.reduced_until.val) ↔ eceGuard c := by
    unfold eceGuard
    rw [e1una, e1ecn, TcpLayerTier1.eceDataEnd_congr e1fin e1max]
  have hece_c : eceBlock c sg = ece := hecev
  cases hb : ece
  · rw [hskip hb]; exact e1cong
  · obtain ⟨rg, -⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM s1 s2 (hcall hb)
    have hbc : eceBlock c sg = true := by rw [hece_c, hb]
    have hg : eceGuard c := by
      by_contra hng; exact hnc ⟨hbc, hng⟩
    rw [rg (hguard1.mpr hg)]; exact e1cong

#print axioms same_ack_handle_ece_cong

/-- `same_ack_ecn_row` for any receive tail that keeps the send state, the agreement and
the retransmission timer of the row `c2` the ACK check left and takes the tail's ECN
steps (`tailEcnCe`); `c2` stays ESTABLISHED. -/
theorem same_ack_ecn_row_tail (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hseg : SegRel sg x.seg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hfin : x.seg.header.flags.fin = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (vsend : c'.send = c2.send) (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit)
    (est2 : c2.state = c.state) :
    c'.agreed = c.agreed ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
    c'.send.fin = c.send.fin ∧ c2.state = c.state ∧
    c'.ecn.ece_owed =
      (if (ce && ecnOn c) = true then true
       else if (ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) ∧
    (eceCut c sg → c'.ecn.cwr_owed = true ∧
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val ∧
      c'.ecn.reduced_until.val ≤ c.send.max.val) ∧
    (¬ eceCut c sg → ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      c2.congestion.recovery = c.congestion.recovery →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .On →
      c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
    ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .Off →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.ecn.timer_hold = true → c.ecn.timer_hold = true ∨
      (eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val)) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val ≤
        c'.timers.retransmit.val ∧
      (c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false →
        c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c))) ∧
    (c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
    (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
    (¬ eceCut c sg → c'.timers.retransmit = c.timers.retransmit) ∧
    (c2.congestion.recovery ≠ c.congestion.recovery →
      ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      c2.congestion.recovery = .Fast ∧
      (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
      (c.agreed.ecn = .Off →
        c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until)) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨tc1, tc2, tc3, tc4⟩ := tailEcnCe_cwr c2 sg ce
  rw [← tecn] at tc1 tc2 tc3 tc4
  -- the ACK check's row
  obtain ⟨position, lifted, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ position.val ∧
      position.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  have noAdvance : ¬ c.send.una.val < position.val := Nat.not_lt.mpr unadvanced
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, -, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, ece2, -, -, afterFin⟩ := inside range
  have finKept : c2.send.fin = c.send.fin := by
    have notClosing : c.state ≠ .Closing := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
    have notLast : c.state ≠ .LastAck := by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h
    simp only [noAdvance, ↓reduceIte] at afterFin
    obtain ⟨ordinary, acknowledged⟩ := afterFin
    by_cases finAcked : (match c.send.fin with
        | .Sent at' => decide (c.send.una.val > at'.val)
        | _ => false) = true
    · have notFinWait : c.state ≠ .FinWait1 := by
        refine hkf1.not_finWait1 lifted ?_
        unfold TcpLayerTopDataGeneralGoTakesText.finAckedBy
        simp only [noAdvance, ↓reduceIte]
        exact finAcked
      exact ((acknowledged finAcked).2.2.2 notFinWait notClosing notLast).2.2.2.2.2.1
    · exact (ordinary (Bool.eq_false_iff.mpr finAcked)).2.2.2.2.2.1
  simp only [noAdvance, ↓reduceIte] at una2
  have hsame : c'.send.una = c.send.una := by rw [vsend, una2]
  obtain ⟨rt1, _⟩ := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit_tail lwB lwE env hgo hest hkf1
    vsend sameTimer hsame
  -- the walk
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt, e1agr,
      hecev, hcall, hskip, hframe, s2una, s2max, s2has, s2last, s2agr, hdup0, hnodup0, hk30, heldMono,
      hentryE⟩ :=
    same_ack_ecn_walk lwE env.sacked hlim env.cong (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo lifted unadvanced
  have hk3 : EcnKeep s3 c2 ∨ EcnEntry s3 c2 := (hk30.imp_left (Or.imp_left And.left)).resolve_right fun hcl => by
    exact absurd hcl.1 (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closing hest)
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hfin0 : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
    have := TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
      (by rw [← hfl]; exact hfin)
    rw [this]; rfl
  have h2 := same_ack_handle_ece (iR := iR) (iM := iM) (eR := eR) (eM := eM) (sg := sg)
    e1ecn e1tim e1cong e1una e1max e1fin e1now e1rtt hecev hcall hskip
  obtain ⟨c21, c22, c23, c24, c25, c26⟩ := h2
  -- `duplicate` on `s2`
  have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [fmss]; exact env.cong.1
  have hguard2 : (s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
      TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una) ↔
      DuplicateFirstGuard c sg.window := by
    unfold DuplicateFirstGuard TcpLayerTopCloseArriveCcSpec.DupFirstGuard
    rw [s2has, s2last, frecov, fdup, frec, s2una]
  have h3 : s3.timers.retransmit = s2.timers.retransmit ∧ s3.ecn.timer_hold = s2.ecn.timer_hold ∧
      (¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → s3.ecn = s2.ecn) ∧
      ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .On →
        s3.ecn.cwr_owed = true ∧ s3.ecn.reduced_until = c.send.max) ∧
      ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .Off → s3.ecn = s2.ecn) := by
    by_cases duplicate : position = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · obtain ⟨hAck, quietTest⟩ := duplicate
      obtain ⟨d1, d2, -, -, -, d6, d7⟩ := duplicate_ecn hmss2 (hdup0 hAck quietTest)
      refine ⟨d1, d2, fun hnf => d6 (fun hh hl hg => hnf ⟨same.mpr hAck, quietTest.1,
          quietTest.2.2.1, hguard2.mp ⟨hh, hl, hg⟩, quietTest.2.2.2⟩),
        fun hf hon => ?_, fun hf hoff => ?_⟩
      · obtain ⟨g1, g2, g3⟩ := hguard2.mpr hf.2.2.2.1
        obtain ⟨d71, -⟩ := d7 g1 g2 g3
        rw [s2max] at d71
        exact d71 (by rw [s2agr]; exact hon)
      · obtain ⟨g1, g2, g3⟩ := hguard2.mpr hf.2.2.2.1
        exact (d7 g1 g2 g3).2 (by rw [s2agr]; exact hoff)
    · have quiet := hnodup0 (fun hAck test => duplicate ⟨hAck, test⟩)
      have noFirst : ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) := by
        rintro ⟨hAck, first⟩
        exact duplicate ⟨same.mp hAck, first.1, hfin0, first.2.1, first.2.2.2⟩
      subst s3
      exact ⟨rfl, rfl, fun _ => rfl, fun hf => (noFirst hf).elim, fun hf => (noFirst hf).elim⟩
  obtain ⟨d31, d32, d33, d34, d35⟩ := h3
  -- a SACK entry (RFC 6675 section 5) after the duplicate stage: not on the third
  -- duplicate ACK, whose row is already in fast recovery
  have hentry : EcnEntry s3 c2 →
      ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) ∧
      s3.send.max = c.send.max ∧ s3.agreed.ecn = c.agreed.ecn ∧ s3.ecn = s2.ecn ∧
      s3.congestion.recovery = c.congestion.recovery := by
    intro ent
    by_cases duplicate : position = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · obtain ⟨hAck, quietTest⟩ := duplicate
      have run := hdup0 hAck quietTest
      obtain ⟨-, -, -, -, d5, d6, -⟩ := duplicate_ecn hmss2 run
      by_cases g : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una
      · have fast := (TcpLayerTopDataGeneralGoSameAckCong.duplicate_first_cold hmss2 g.1 g.2.1 g.2.2
          run).2.2.2.2.2.1
        rw [ent.2.2.2.1] at fast
        cases fast
      · have noFirst : ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) :=
          fun hf => g (hguard2.mpr hf.2.2.2.1)
        have rf := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss2 run
        have hframe3 : s3.congestion.recovery = s2.congestion.recovery ∧ s3.send = s2.send := by
          by_cases moved : s2.has_rx_ack_window = false ∨ s2.last_rx_ack_window ≠ sg.window
          · obtain ⟨-, e, -, -, fr⟩ := rf.1 moved
            exact ⟨congrArg (·.recovery) e, fr.1⟩
          · have heard : s2.has_rx_ack_window = true := by
              cases hh : s2.has_rx_ack_window
              · exact absurd (Or.inl hh) moved
              · rfl
            have lastW : s2.last_rx_ack_window = sg.window := by
              by_contra hne
              exact moved (Or.inr hne)
            obtain ⟨dq, -, fr⟩ := rf.2 heard lastW (fun hg => g ⟨heard, lastW, hg⟩)
            exact ⟨congrArg (·.recovery) dq.1, fr.1⟩
        exact ⟨noFirst, (congrArg (·.max) hframe3.2).trans s2max,
          (congrArg (·.ecn) d5).trans s2agr, d6 (fun hh hl hg => g ⟨hh, hl, hg⟩),
          hframe3.1.trans frecov⟩
    · have quiet := hnodup0 (fun hAck test => duplicate ⟨hAck, test⟩)
      have noFirst : ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) := by
        rintro ⟨hAck, first⟩
        exact duplicate ⟨same.mp hAck, first.1, hfin0, first.2.1, first.2.2.2⟩
      subst s3
      exact ⟨noFirst, s2max, s2agr, rfl, frecov⟩
  -- outside the third duplicate ACK the duplicate stage keeps the recovery state
  have hs3rec : ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      s3.congestion.recovery = c.congestion.recovery := by
    intro hnf
    by_cases duplicate : position = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · obtain ⟨hAck, quietTest⟩ := duplicate
      have run := hdup0 hAck quietTest
      by_cases g : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window ∧
          TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una
      · exact absurd ⟨same.mpr hAck, quietTest.1, quietTest.2.2.1, hguard2.mp g,
          quietTest.2.2.2⟩ hnf
      · have rf := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet hmss2 run
        by_cases moved : s2.has_rx_ack_window = false ∨ s2.last_rx_ack_window ≠ sg.window
        · obtain ⟨-, e, -, -, -⟩ := rf.1 moved
          exact (congrArg (·.recovery) e).trans frecov
        · have heard : s2.has_rx_ack_window = true := by
            cases hh : s2.has_rx_ack_window
            · exact absurd (Or.inl hh) moved
            · rfl
          have lastW : s2.last_rx_ack_window = sg.window := by
            by_contra hne
            exact moved (Or.inr hne)
          obtain ⟨dq, -, -⟩ := rf.2 heard lastW (fun hg => g ⟨heard, lastW, hg⟩)
          exact (congrArg (·.recovery) dq.1).trans frecov
    · have quiet := hnodup0 (fun hAck test => duplicate ⟨hAck, test⟩)
      subst s3
      exact frecov
  have k32 : c2.timers.retransmit = s3.timers.retransmit := by
    rcases hk3 with k | k
    · exact k.2.1
    · exact k.2.1
  have khold : c2.ecn.timer_hold = s3.ecn.timer_hold := by
    rcases hk3 with k | k
    · rw [k.1]
    · rw [k.1]
      unfold TcpLayerArrive.sackEntryEcn
      split <;> rfl
  have hc2 : c2.ecn = s3.ecn ∨ (c2.congestion.recovery ≠ c.congestion.recovery ∧
      c.agreed.ecn = .On ∧
      ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) ∧
      c2.ecn.cwr_owed = true ∧ c2.ecn.reduced_until = c.send.max) := by
    rcases hk3 with k | k
    · exact Or.inl k.1
    · obtain ⟨nf, smax, sagr, -, srec⟩ := hentry k
      obtain ⟨ke, -, -, knone, kfast⟩ := k
      cases hon : c.agreed.ecn with
      | Off =>
        left
        rw [ke, sagr, hon]
        try rfl
      | On =>
        right
        refine ⟨?_, rfl, nf, ?_, ?_⟩
        · rw [kfast, ← srec, knone]
          intro h
          cases h
        · rw [ke, sagr, hon]
          try rfl
        · rw [ke, sagr, hon, smax]
          try rfl
  -- the processed row
  have hret : c'.timers.retransmit = s2.timers.retransmit := by rw [sameTimer, k32, d31]
  have hhold : c'.ecn.timer_hold = s2.ecn.timer_hold := by rw [tc3, khold, d32]
  refine ⟨tagr.trans agr2, hsame, by rw [vsend, max2], by rw [vsend, finKept],
    est2, ?_, fun hc => ?_,
    fun hnc hnf hrec => ?_, fun hf hon => ?_, fun hf hoff => ?_, fun h => ?_, fun h => ?_,
    fun hc hcw => ?_, rt1, (fun held => by rw [hret]; exact heldMono held), fun hnc => ?_,
    fun hrc hnf => ?_⟩
  · rw [tc4, ece2]
    have hon : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [agr2]
    rw [hon, agr2]
  · rcases hc2 with k31 | ⟨-, -, -, ho, hr⟩
    · by_cases hF : (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg)
      · by_cases hon : c.agreed.ecn = .On
        · obtain ⟨a1, a2⟩ := d34 hF hon
          rw [tc1, tc2, k31, a2]
          exact ⟨a1, TcpLayerTier1.eceDataEnd_le_max c.send, Nat.le_refl _⟩
        · have hoff : c.agreed.ecn = .Off := by cases h : c.agreed.ecn <;> simp_all
          have := hc.1
          unfold eceBlock ecnOn at this
          rw [hoff] at this; simp at this
      · obtain ⟨owed, marker⟩ := c21 hc
        rw [tc1, tc2, k31, d33 hF, marker]
        exact ⟨owed, Nat.le_refl _, TcpLayerTier1.eceDataEnd_le_max c.send⟩
    · rw [tc1, tc2, hr]
      exact ⟨ho, TcpLayerTier1.eceDataEnd_le_max c.send, Nat.le_refl _⟩
  · rcases hc2 with k31 | ⟨hrc, -⟩
    · rw [tc1, tc2, k31, d33 hnf, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · exact absurd hrec hrc
  · rcases hc2 with k31 | ⟨-, -, nf, -⟩
    · obtain ⟨a1, a2⟩ := d34 hf hon
      rw [tc1, tc2, k31]; exact ⟨a1, a2⟩
    · exact absurd hf nf
  · rcases hc2 with k31 | ⟨-, -, nf, -⟩
    · have hnc : ¬ eceCut c sg := by
        intro hc; have := hc.1; unfold eceBlock ecnOn at this; rw [hoff] at this; simp at this
      rw [tc1, tc2, k31, d35 hf hoff, (c22 hnc).1]; exact ⟨rfl, rfl⟩
    · exact absurd hf nf
  · rw [hhold]; exact c24 h
  · rw [hhold] at h; exact c25 h
  · obtain ⟨a1, a2, a3⟩ := c26 hc hcw
    exact ⟨by rw [hhold]; exact a1, by rw [hret]; exact a2, fun hfar => by rw [hret]; exact a3 hfar⟩
  · rw [hret]; exact (c22 hnc).2
  · -- the SACK entry (RFC 6675 section 5): fast recovery, with ECN on its marker (CWR owed,
    -- `reduced_until` at SND.MAX, RFC 3168 section 6.1.2), with ECN off the ECN state kept
    have hent : EcnEntry s3 c2 :=
      hentryE (by rw [est2]; exact hest.ne_timeWait) (fun h => hrc (h.trans (hs3rec hnf)))
    obtain ⟨-, smax, sagr, -, -⟩ := hentry hent
    obtain ⟨ke, -, -, -, kfast⟩ := hent
    refine ⟨kfast, fun hon => ?_, fun hoff => ?_⟩
    · rw [tc1, tc2, ke, sagr, hon, smax]
      exact ⟨rfl, rfl⟩
    · have hnc : ¬ eceCut c sg := by
        intro hc; have := hc.1; unfold eceBlock ecnOn at this; rw [hoff] at this; simp at this
      rcases hc2 with k31 | ⟨-, hon, -⟩
      · rw [tc1, tc2, k31, d33 hnf, (c22 hnc).1]; exact ⟨rfl, rfl⟩
      · rw [hoff] at hon; cases hon

#print axioms same_ack_ecn_row_tail

/-- The processed row's ECN state and retransmission timer on the same-ACK
slice, read from the translated ACK check and receive tail: the agreement is
kept; `ece_owed` takes the tail's `<CWR>` and CE steps; `cwr_owed` and
`reduced_until = SND.MAX` are set by a `handle_ece` cut or a fast retransmit
with ECN on, and kept otherwise; the timer hold is never cleared and is set
only by a cut at one segment, which also arms the retransmission timer at
now + RTO unless it already runs later. -/
theorem same_ack_ecn_row (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg} {bytes : Slice U8}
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
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false) :
    c'.agreed = c.agreed ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
    c'.send.fin = c.send.fin ∧ c'.state = c.state ∧
    c'.ecn.ece_owed =
      (if (ce && ecnOn c) = true then true
       else if (ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) ∧
    (eceCut c sg → c'.ecn.cwr_owed = true ∧
      (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val ∧
      c'.ecn.reduced_until.val ≤ c.send.max.val) ∧
    (¬ eceCut c sg → ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      c2.congestion.recovery = c.congestion.recovery →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .On →
      c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
    ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) → c.agreed.ecn = .Off →
      c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (c'.ecn.timer_hold = true → c.ecn.timer_hold = true ∨
      (eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val)) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val ≤
        c'.timers.retransmit.val ∧
      (c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false →
        c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c))) ∧
    (c'.timers.retransmit = c.timers.retransmit ∨
      c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)) ∧
    (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
    (¬ eceCut c sg → c'.timers.retransmit = c.timers.retransmit) ∧
    (c2.congestion.recovery ≠ c.congestion.recovery →
      ¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
      c2.congestion.recovery = .Fast ∧
      (c.agreed.ecn = .On → c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max) ∧
      (c.agreed.ecn = .Off →
        c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until)) := by
  -- the receive tail
  obtain ⟨view, -, -, sameTimer, est2, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, -, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩ :=
    same_ack_ecn_row_tail (x := x) lwB lwE env hseg hgo hest hkf1 hfin hnoadv vsend tagr tecn sameTimer est2
  exact ⟨r1, r2, r3, r4, vstate.trans r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17⟩

#print axioms same_ack_ecn_row

/-- The same-ACK slice keeps ISS: the receive tail keeps the ACK check's send
state (`vsend`), and the ACK check keeps ISS. -/
theorem same_ack_iss_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hseg : SegRel sg x.seg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (vsend : c'.send = c2.send) :
    c'.send.iss = c.send.iss := by
  obtain ⟨position, lifted, unadvanced, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ position.val ∧
      position.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  obtain ⟨-, -, -, -, -, -, -, -, -, iss2, -⟩ := inside range
  rw [vsend, iss2]

#print axioms same_ack_iss_kept

end Row

/-! ## `ecn_sync` over a same-ACK receive and its quiet reaction -/

section Spec

open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact QuietEntry quietReact_react quietEntry_react
  cw_list rto_append_quiet)
open TcpLayerTopDataGeneralGoAckObs (CwndOnly cwndOnly_proj)

theorem quietEntry_not_received {e : Entry Msg} (h : QuietEntry e) (y : Rx) (my : RecvMore) :
    e ≠ .received y my := by
  rcases h with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> intro h <;> cases h

/-- An urgent report leaves the last reduction. -/
theorem lastReductionOffset_snoc_urgent (a : Agreed) (tr : List (Entry Msg)) (t n : Nat) :
    lastReductionOffset a (tr ++ [.report t (.urgent n)]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  rfl

/-- An urgent report leaves the window's reduction. -/
theorem reducedThisWindow_snoc_urgent (a : Agreed) (tr : List (Entry Msg)) (t n : Nat) :
    reducedThisWindow a (tr ++ [.report t (.urgent n)]) = reducedThisWindow a tr := by
  have hsn : sentNew a (tr ++ [.report t (.urgent n)]) = sentNew a tr :=
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a _ _ (by intro s m h; cases h)
  have hproj : proj (tr ++ [Entry.report (Message := Msg) t (.urgent n)]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_urgent, hsn, hproj]

theorem lastReductionOffset_snoc_cut (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (he : ((∃ t, e = .wire (.cwndReduced t)) ∧ congestionSignal a tr = true) ∨
      (∃ t y, e = .lossDetected t y)) :
    lastReductionOffset a (tr ++ [e]) = some (sentNew a tr) := by
  unfold lastReductionOffset
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  rcases he with ⟨⟨t, rfl⟩, hs⟩ | ⟨t, y, rfl⟩
  · simp [hs]
  · rfl

/-- A `cwndReduced` that answers no congestion signal leaves the last reduction. -/
theorem lastReductionOffset_snoc_cwndReduced_quiet (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (hs : congestionSignal a tr = false) :
    lastReductionOffset a (tr ++ [.wire (.cwndReduced t)]) = lastReductionOffset a tr := by
  unfold lastReductionOffset
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, hs, Bool.false_eq_true, ↓reduceIte]

/-- After `cwndReduced` or a loss detection the window counts as reduced. -/
theorem reducedThisWindow_snoc_cut (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (he : ((∃ t, e = .wire (.cwndReduced t)) ∧ congestionSignal a tr = true) ∨
      (∃ t y, e = .lossDetected t y)) :
    reducedThisWindow a (tr ++ [e]) = true := by
  have hsn : sentNew a (tr ++ [e]) = sentNew a tr :=
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a tr e
      (by rcases he with ⟨⟨t, rfl⟩, -⟩ | ⟨t, y, rfl⟩ <;> intro s m h <;> cases h)
  unfold reducedThisWindow
  rw [lastReductionOffset_snoc_cut a tr e he, hsn]
  simp

/-- A congestion record keeps a reduced window reduced. -/
theorem reducedThisWindow_snoc_congestion_true (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (cv : CongestionVars) (h : reducedThisWindow a tr = true) :
    reducedThisWindow a (tr ++ [.congestion t cv]) = true := by
  obtain ⟨-, -, hlro⟩ := TcpLayerTopDataProcBurstObs.congestion_specific_obs a tr t cv
  have key : ∀ (b : Bool) (s : Nat) (L : Option Nat),
      ((if b = true then some s else L) = some s) ∨ ((if b = true then some s else L) = L) := by
    intro b s L; cases b <;> simp
  have hor : lastReductionOffset a (tr ++ [.congestion t cv]) = some (sentNew a tr) ∨
      lastReductionOffset a (tr ++ [.congestion t cv]) = lastReductionOffset a tr := by
    rw [hlro]
    cases congestionNow tr with
    | none => exact Or.inr rfl
    | some pc => dsimp only; exact key _ _ _
  rcases hor with hset | hun
  · exact TcpLayerTopDataProcBurstObs.reducedThisWindow_snoc_congestion_of_set a tr t cv hset
  · rw [TcpLayerTopDataProcBurstObs.reducedThisWindow_snoc_congestion_of_unchanged a tr t cv hun]
    exact h

/-- Quiet entries keep a reduced window reduced. -/
theorem reducedThisWindow_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, QuietEntry e) (h : reducedThisWindow a tr = true) :
    reducedThisWindow a (tr ++ es) = true := by
  induction es using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w e ih =>
    rw [← List.append_assoc]
    have ih' := ih (fun e' he' => hes e' (List.mem_append_left _ he'))
    rcases hes e (List.mem_append_right _ (List.mem_singleton_self _)) with
      (⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩) | ⟨t, n, rfl⟩
    · exact reducedThisWindow_snoc_congestion_true a _ t cv ih'
    · cases hs : congestionSignal a (tr ++ w)
      · have hsn : sentNew a ((tr ++ w) ++ [.wire (.cwndReduced t)]) = sentNew a (tr ++ w) :=
          TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a _ _ (by intro s m h; cases h)
        have hl := lastReductionOffset_snoc_cwndReduced_quiet a (tr ++ w) t hs
        have hproj : proj ((tr ++ w) ++ [Entry.wire (.cwndReduced t)]) =
            proj (tr ++ w) ++ [.cwndReduced t] := by
          simp [proj, List.filterMap_append, Entry.event?]
        unfold reducedThisWindow at ih' ⊢
        rw [hl, hsn, hproj, TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced]
        exact ih'
      · exact reducedThisWindow_snoc_cut a _ _ (Or.inl ⟨⟨t, rfl⟩, hs⟩)
    · exact reducedThisWindow_snoc_cut a _ _ (Or.inr ⟨t, y, rfl⟩)
    · rw [reducedThisWindow_snoc_urgent]; exact ih'

/-- Quiet entries send no data, and leave the last reduction's
offset or set it to the data sent so far. -/
theorem reductionOffsets_append_quiet (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, QuietEntry e) :
    sentNew a (tr ++ es) = sentNew a tr ∧
    (lastReductionOffset a (tr ++ es) = lastReductionOffset a tr ∨
      lastReductionOffset a (tr ++ es) = some (sentNew a tr)) := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton w e ih =>
    obtain ⟨ihs, ihl⟩ := ih (fun e' he' => hes e' (List.mem_append_left _ he'))
    rw [← List.append_assoc]
    have he : QuietEntry e := hes e (List.mem_append_right _ (List.mem_singleton_self _))
    have hns : ∀ s m, e ≠ .sent s m := by
      rcases he with (⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩) | ⟨t, n, rfl⟩ <;> intro s m h <;> cases h
    refine ⟨by rw [TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ hns, ihs], ?_⟩
    rcases he with (⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩) | ⟨t, n, rfl⟩
    · obtain ⟨-, -, hlro⟩ := TcpLayerTopDataProcBurstObs.congestion_specific_obs a (tr ++ w) t cv
      rw [hlro]
      cases congestionNow (tr ++ w) with
      | none => exact ihl
      | some pc =>
        dsimp only
        split_ifs
        · right; rw [ihs]
        · exact ihl
    · cases hs : congestionSignal a (tr ++ w)
      · rw [lastReductionOffset_snoc_cwndReduced_quiet a _ t hs]; exact ihl
      · right; rw [lastReductionOffset_snoc_cut a _ _ (Or.inl ⟨⟨t, rfl⟩, hs⟩), ihs]
    · right; rw [lastReductionOffset_snoc_cut a _ _ (Or.inr ⟨t, y, rfl⟩), ihs]
    · rw [lastReductionOffset_snoc_urgent]; exact ihl

/-- A receive that leaves SND.UNA keeps the window's reduction. -/
theorem reducedThisWindow_snoc_rx_same (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore)
    (hun : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una) :
    reducedThisWindow a (tr ++ [.received x m]) = reducedThisWindow a tr := by
  have hlro : lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr := by
    unfold lastReductionOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rfl
  unfold reducedThisWindow
  rw [hlro,
    TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent a tr _ (fun s m h => by cases h),
    TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received,
    TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received]
  simp only [hun, TcpProtoSpec.SendStream.lt32_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- A non-SYN receive names no peer SYN. -/
theorem peerSyns_snoc_nonsyn (p : List Event) (x : Rx) (h : x.seg.header.flags.syn = false) :
    peerSyns (p ++ [.received x]) = peerSyns p := by
  unfold peerSyns
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hni : x.seg.isInitialSyn = false := by unfold Segment.isInitialSyn; simp [h]
  have hnsa : x.seg.isSynAck = false := by unfold Segment.isSynAck; simp [h]
  have h1 : (rxs (p ++ [.received x])).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) =
      (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) := by
    rw [hrxs, List.find?_append]
    cases (rxs p).find? _ with
    | some _ => rfl
    | none => simp [hni]
  have h2 : (withPrefix (p ++ [.received x])).findSome? (fun pe =>
      match pe.2 with
      | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) =
      (withPrefix p).findSome? (fun pe =>
      match pe.2 with
      | .received r => if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pe.1 r) then some r.seg else none
      | _ => none) := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.findSome?_append]
    cases (withPrefix p).findSome? _ with
    | some _ => rfl
    | none =>
      simp only [List.findSome?_cons, List.findSome?_nil, hnsa, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      rfl
  dsimp only
  rw [h1]
  exact congrArg (fun o => List.filterMap id
    [Option.map (fun x => x.seg) (List.find? (fun r => r.seg.isInitialSyn && r.d.action == .process) (rxs p)), o]) h2

theorem txs_snoc_rx (p : List Event) (x : Rx) : txs (p ++ [.received x]) = txs p := by
  unfold txs; rw [List.filterMap_append]; simp [Event.tx?]

theorem ecnMayMark_snoc_nonsyn (p : List Event) (x : Rx) (h : x.seg.header.flags.syn = false) :
    ecnMayMark (p ++ [.received x]) = ecnMayMark p := by
  unfold ecnMayMark; rw [txs_snoc_rx, peerSyns_snoc_nonsyn p x h]

theorem ecnRequired_snoc_nonsyn (p : List Event) (x : Rx) (h : x.seg.header.flags.syn = false) :
    ecnRequired (p ++ [.received x]) = ecnRequired p := by
  unfold ecnRequired; rw [txs_snoc_rx, peerSyns_snoc_nonsyn p x h]

/-- A non-SYN receive keeps the peer's processed SYN. -/
theorem peerSyn_snoc_nonsyn (p : List Event) (x : Rx) (h : x.seg.header.flags.syn = false) :
    peerSyn (p ++ [.received x]) = peerSyn p := by
  unfold peerSyn
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  rw [hrxs, List.find?_append]
  cases (rxs p).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | some _ => rfl
  | none => simp [Segment.isSyn, h]

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- **A quiet same-ACK reaction moves no reduction** (RFC 3168 section 6.1.2):
when the reaction `rs` after the receive projects to no protocol event, holds
no loss detection, and every congestion record in it that strictly lowers cwnd
is the first record and falls in SACK loss recovery (`hdrop`: recovery
deflation, `isRecoveryDeflation`, the pipe limit of RFC 6675), while an
ECN-Echo with ECN on falls in the reduced window (`hin`), the log's last
reduction is the one before the receive. A strict drop is deflation, so no
`strictDrop`; an ECN-Echo at one segment is not fresh, since the window is
already reduced (ecn_sync clause 7), so no `floorEce`. Natively the SACK
recovery limit (`congestion::sack_window`, layers/tcp/src/congestion.rs:222,
from `sack_recovery` on a duplicate ACK in fast recovery) is the one same-ACK
drop outside `handle_ece`'s cut; witness layers/tcp/tests/loss_entry_window.rs
`ece_duplicate_ack_in_sack_recovery_lowers_cwnd`. -/
theorem lastReductionOffset_quiet_keep {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    {c : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hrs : ∀ e ∈ rs, QuietEntry e) (hp : proj rs = [])
    (hin : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val)
    (hloss : ∀ t y, Entry.lossDetected t y ∉ rs)
    (hdrop : ∀ i t cv pc, rs[i]? = some (Entry.congestion t cv) →
      congestionNow (entries inc.log ++ Entry.received x m :: rs.take i) = some pc →
      cv.cwnd < pc.cwnd →
      (∀ k < i, ∀ t' cv', rs[k]? ≠ some (Entry.congestion t' cv')) ∧
      (inRecovery inc.agreed (entries inc.log) = true ∨
        (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
      sackAgreed inc.proto = true) :
    lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++ rs) =
      lastReductionOffset inc.agreed (entries inc.log) := by
  obtain ⟨-, o2, -, -, -, -, o7, -, -⟩ := hm.ecn_sync hft
  have hP : ∀ n, n ≤ rs.length →
      lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++ rs.take n) =
        lastReductionOffset inc.agreed (entries inc.log) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [List.take_zero, List.append_nil]
      unfold lastReductionOffset
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
      rfl
    | succ n ih =>
      intro hn
      have hlt : n < rs.length := hn
      have ih' := ih (Nat.le_of_lt hlt)
      have hget : rs[n]? = some rs[n] := List.getElem?_eq_getElem hlt
      have hmem : rs[n] ∈ rs := List.getElem_mem hlt
      rw [List.take_add_one, hget, Option.toList_some, ← List.append_assoc]
      rcases hrs _ hmem with (⟨t, cv, hce⟩ | ⟨t, hce⟩ | ⟨t, y, hce⟩) | ⟨t, k, hce⟩
      · -- a congestion record: no strict drop outside deflation and no fresh echo
        have hreact : ∀ e ∈ rs.take n, e.isReaction = true := by
          intro e he
          have he' := List.mem_of_mem_take he
          rcases hrs e he' with (⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨t1, y1, rfl⟩) | ⟨_, _, rfl⟩
          · rfl
          · rfl
          · exact absurd he' (hloss t1 y1)
          · rfl
        have hQ : entries inc.log ++ [Entry.received x m] ++ rs.take n =
            entries inc.log ++ Entry.received x m :: rs.take n := by simp
        have htrig := TcpLayerTopDataProcTail.lastTrigger_append_head_react (entries inc.log)
          (Entry.received x m) (rs.take n) rfl hreact
        have htake := TcpLayerTopDataProcTail.take_append_head_react (entries inc.log)
          (Entry.received x m) (rs.take n)
        have hdropL := TcpLayerTopDataProcTail.drop_append_head_react (entries inc.log)
          (Entry.received x m) (rs.take n)
        rw [hQ] at ih' ⊢
        rw [hce]
        obtain ⟨-, -, hlro⟩ := TcpLayerTopDataProcBurstObs.congestion_specific_obs inc.agreed
          (entries inc.log ++ Entry.received x m :: rs.take n) t cv
        rw [hlro]
        cases hpc : congestionNow (entries inc.log ++ Entry.received x m :: rs.take n) with
        | none => exact ih'
        | some pc =>
          dsimp only
          split_ifs with hif
          · exfalso
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hif
            rcases hif with ⟨⟨hcw, hnd⟩, -⟩ | ⟨-, hfl⟩
            · -- a strict drop is SACK recovery deflation
              obtain ⟨hfirst, hrec, hsack⟩ := hdrop n t cv pc (by rw [hget, hce]) hpc hcw
              have hnoc : (rs.take n).any Entry.isCongestion = false := by
                rw [List.any_eq_false]
                intro e he hc
                obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.mp he
                rw [List.getElem?_take] at hk0
                split at hk0
                · rename_i hk0n
                  cases e with
                  | congestion t' cv' => exact hfirst k0 hk0n t' cv' hk0
                  | _ => cases hc
                · cases hk0
              have hsack' : sackAgreed (proj (entries inc.log)) = true := hsack
              have hdefl : isRecoveryDeflation inc.agreed
                  (entries inc.log ++ Entry.received x m :: rs.take n) = true := by
                unfold isRecoveryDeflation
                rw [htrig]
                dsimp only
                rw [hdropL, htake, hnoc, hsack']
                rcases hrec with h | h <;> simp [h]
              rw [hdefl] at hnd
              cases hnd
            · -- an echo at one segment in the reduced window is not fresh
              rw [htrig] at hfl
              dsimp only at hfl
              rw [htake, ih'] at hfl
              simp only [Bool.and_eq_true, beq_iff_eq] at hfl
              obtain ⟨⟨⟨-, hece⟩, hmay⟩, hfresh⟩ := hfl
              have hred := o7 (hin hece (o2 hmay))
              unfold reducedThisWindow at hred
              cases hl : lastReductionOffset inc.agreed (entries inc.log) with
              | none => rw [hl] at hred; cases hred
              | some off =>
                rw [hl] at hfresh
                simp only [hl] at hred
                simp only [Bool.not_eq_true'] at hfresh
                rw [hred] at hfresh
                cases hfresh
          · exact ih'
      · -- `cwndReduced` projects to a protocol event
        exfalso
        have hall : proj (rs.take (n + 1) ++ rs.drop (n + 1)) = [] := by
          rw [List.take_append_drop]; exact hp
        rw [List.take_add_one, hget, Option.toList_some, TcpLayerTopDataRfc.proj_append,
          TcpLayerTopDataRfc.proj_append, hce,
          show proj [Entry.wire (Event.cwndReduced t) (Message := Msg)] = [.cwndReduced t] from rfl]
          at hall
        simp at hall
      · exact absurd (hce ▸ hmem) (hloss t y)
      · rw [hce, lastReductionOffset_snoc_urgent]
        exact ih'
  have h := hP rs.length (Nat.le_refl _)
  rwa [List.take_length] at h

#print axioms lastReductionOffset_quiet_keep

/-- `hquietRed` of `same_ack_ecn_sync_open` for the same-ACK quiet reaction after an optional
urgent report, `optEntry u (report urgent) ++ quietReaction c c' t cut`: it holds no loss
detection, and with nothing projected (no `cwndReduced`, so no cut record) its one possible
congestion record is the row's new values after the receive and the report, which keep the old
log's congestion values (`hcongL`, the row's cwnd); so a strict drop is `c'` lowering cwnd
without a cut, which `hdrop` places in SACK loss recovery. -/
theorem quietReaction_quietRed {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {t : Nat} {u : Option Nat} {cut : Bool} {rs : List (Entry Msg)}
    (hrs : rs = TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report t (.urgent n)) ++
      TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t cut)
    (hcongL : ∀ pc, congestionNow (entries inc.log) = some pc → pc.cwnd = c.congestion.cwnd.val)
    (hdrop : cut = false → c'.congestion.cwnd.val < c.congestion.cwnd.val →
      (inRecovery inc.agreed (entries inc.log) = true ∨
        (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
      sackAgreed inc.proto = true)
    (hp : proj rs = []) :
    (∀ t y, Entry.lossDetected t y ∉ rs) ∧
    ∀ i t cv pc, rs[i]? = some (Entry.congestion t cv) →
      congestionNow (entries inc.log ++ Entry.received x m :: rs.take i) = some pc →
      cv.cwnd < pc.cwnd →
      (∀ k < i, ∀ t' cv', rs[k]? ≠ some (Entry.congestion t' cv')) ∧
      (inRecovery inc.agreed (entries inc.log) = true ∨
        (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
      sackAgreed inc.proto = true := by
  have hrx : congestionNow (entries inc.log ++ [Entry.received x m]) =
      congestionNow (entries inc.log) :=
    TcpLayerTopDataProcSnd.congestionNow_snoc_rx _ x m
  have hrep : ∀ n, congestionNow (entries inc.log ++ [Entry.received x m,
      Entry.report t (.urgent n)]) = congestionNow (entries inc.log) := by
    intro n
    rw [show entries inc.log ++ [Entry.received x m, Entry.report t (.urgent n)] =
        (entries inc.log ++ [Entry.received x m]) ++ [Entry.report t (.urgent n)] by simp,
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
        (fun _ _ h => by cases h) (fun _ _ h => by cases h), hrx]
  by_cases hsame : c'.congestion.cwnd = c.congestion.cwnd ∧
      c'.congestion.ssthresh = c.congestion.ssthresh ∧ c'.ecn.reduced_until = c.ecn.reduced_until
  · -- no congestion record
    have hq : (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t cut : List (Entry Msg)) =
        [] := by
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      simp only [hsame, and_self, ↓reduceIte]
    rw [hq, List.append_nil] at hrs
    subst hrs
    cases u with
    | none =>
      refine ⟨fun _ _ h => by simp at h, fun i _ _ _ hi => ?_⟩
      simp at hi
    | some n =>
      refine ⟨fun _ _ h => by simp at h, fun i _ _ _ hi => ?_⟩
      rcases i with _ | i <;> simp at hi
  · have hq : (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t cut : List (Entry Msg)) =
        Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩ :: TcpLayerTopDataProcBurst.optCwnd cut t := by
      unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
      simp only [hsame, ↓reduceIte]
    rw [hq] at hrs
    cases cut with
    | true =>
      -- a cut records `cwndReduced`, which projects
      exfalso
      subst hrs
      cases u <;> simp [proj, Entry.event?] at hp
    | false =>
      rw [TcpLayerTopDataProcBurst.optCwnd_false] at hrs
      subst hrs
      have hpc0 : ∀ pc, congestionNow (entries inc.log) = some pc →
          c'.congestion.cwnd.val < pc.cwnd →
          (inRecovery inc.agreed (entries inc.log) = true ∨
            (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
          sackAgreed inc.proto = true := by
        intro pc hpc hlt
        rw [hcongL pc hpc] at hlt
        exact hdrop rfl hlt
      cases u with
      | none =>
        refine ⟨fun _ _ h => by simp at h, fun i t' cv pc hi hpc hlt => ?_⟩
        rcases i with _ | i
        · simp only [TcpLayerTopDataProcBurst.optEntry_none, List.nil_append,
            List.getElem?_cons_zero, Option.some.injEq, Entry.congestion.injEq] at hi
          obtain ⟨-, rfl⟩ := hi
          rw [List.take_zero, hrx] at hpc
          exact ⟨fun k hk => absurd hk (Nat.not_lt_zero _), hpc0 pc hpc hlt⟩
        · simp at hi
      | some n =>
        refine ⟨fun _ _ h => by simp at h, fun i t' cv pc hi hpc hlt => ?_⟩
        rcases i with _ | _ | i
        · simp at hi
        · simp only [TcpLayerTopDataProcBurst.optEntry_some, List.singleton_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Entry.congestion.injEq] at hi
          obtain ⟨-, rfl⟩ := hi
          simp only [TcpLayerTopDataProcBurst.optEntry_some, List.singleton_append,
            List.take_succ_cons, List.take_zero] at hpc
          rw [hrep] at hpc
          refine ⟨fun k hk t'' cv' hk' => ?_, hpc0 pc hpc hlt⟩
          rcases k with _ | k
          · simp at hk'
          · omega
        · simp at hi

#print axioms quietReaction_quietRed

/-- `RowMatchesInc.ecn_sync` of the processed row for the record's new log
`inc.log ++ .received x m :: rs` after a same-ACK arrival with a quiet
reaction `rs`, from the run's row facts: either the reaction records no
`cwndReduced` and the row keeps `cwr_owed` and `reduced_until`, or the
reaction ends with `cwndReduced` and the row owes CWR with `reduced_until` at
SND.MAX (RFC 3168 section 6.1.2). `hfloor` is the run's reset of the
retransmission timer on an ECN-Echo at one segment. The old log need not be
established: one that is not has no congestion record (`hcongL`), so the
ECN-Echo timer clause holds vacuously at the arrival. For the reduction
marker (clause 11): `hiss` (ISS kept), `hsyn'` (the processed row not in
SYN-SENT), `hcov` (a recorded `cwndReduced` has `reduced_until` at least the
data end, which passes ISS), `hin` (with nothing recorded, an ECN-Echo
with ECN on falls in the reduced window) and `hquietRed` (with nothing
recorded and ECN on, no loss detection, and a strict cwnd drop is the first
record and falls in SACK loss recovery). -/
theorem same_ack_ecn_sync_open {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hntw : c.state ≠ .TimeWait)
    (hcongL : established inc.agreed inc.proto = false → congestionNow (entries inc.log) = none)
    (hestL1 : established inc.agreed inc.proto = true →
      established inc.agreed (inc.proto ++ [.received x]) = true)
    (hact : x.d.action = .process) (hsynx : x.seg.header.flags.syn = false)
    (hun : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una)
    (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, QuietEntry e)
    (hagr : c'.agreed = c.agreed) (huna : c'.send.una = c.send.una)
    (hmax : c'.send.max = c.send.max) (hfin : c'.send.fin = c.send.fin)
    (sent : c.send.iss.val < c.send.max.val)
    (hece : c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hcase : (proj rs = [] ∧ c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) ∨
      (∃ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] ∧ c'.ecn.cwr_owed = true ∧
        c'.ecn.reduced_until.val ≤ c.send.max.val ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: rs0) = true))
    (hhold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hmono : c.ecn.timer_hold = true →
      c.timers.retransmit.val ≤ c'.timers.retransmit.val)
    (hfloor : c'.state ≠ .TimeWait → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ (c.send.una.val < c.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat))
    (hiss : c'.send.iss = c.send.iss) (hsyn' : c'.state ≠ .SynSent)
    (hcov : ∀ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] →
      c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val ∧
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val)
    (hin : proj rs = [] → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val)
    (hquietRed : proj rs = [] → c.agreed.ecn = .On →
      (∀ t y, Entry.lossDetected t y ∉ rs) ∧
      ∀ i t cv pc, rs[i]? = some (Entry.congestion t cv) →
        congestionNow (entries inc.log ++ Entry.received x m :: rs.take i) = some pc →
        cv.cwnd < pc.cwnd →
        (∀ k < i, ∀ t' cv', rs[k]? ≠ some (Entry.congestion t' cv')) ∧
        (inRecovery inc.agreed (entries inc.log) = true ∨
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
        sackAgreed inc.proto = true) :
    Fld.ecn_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: rs)) := by
  dsimp only [Fld.holds]
  intro _
  have hent : entries (procInc inc (Entry.received x m :: rs)).log =
      entries inc.log ++ Entry.received x m :: rs := procInc_entries _ _
  have hproto : (procInc inc (Entry.received x m :: rs)).proto =
      inc.proto ++ [.received x] ++ proj rs :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m rs
  have hagrI : (procInc inc (Entry.received x m :: rs)).agreed = inc.agreed := rfl
  have hproj : proj (entries inc.log) = inc.proto := rfl
  rw [hent, hproto, hagrI, hagr, huna, TcpLayerTier1.eceDataEnd_congr hfin hmax]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o9, o10⟩ := hm.ecn_sync hft
  have ceiling : c.send.max.val ≤ TcpLayerTier1.ecnReductionCeiling c'.send := by
    rw [← hmax]
    exact Nat.le_max_left _ _
  have marker : c.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling c'.send :=
    o10.2.1.trans ((le_of_eq (TcpLayerTier1.ecnReductionCeiling_eq_max sent)).trans ceiling)
  have hws : CwndOnly (proj rs) := cwndOnly_proj (fun e he => quietEntry_react (hrs e he))
  -- the protocol observers
  have eEct : ectEver (inc.proto ++ [.received x] ++ proj rs) = ectEver inc.proto := by
    rw [cw_list ectEver (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ectEver_cw true t p) _ _ hws,
      TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]
  have eMay : ecnMayMark (inc.proto ++ [.received x] ++ proj rs) = ecnMayMark inc.proto := by
    rw [cw_list ecnMayMark (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ecnMayMark_cw true t p) _ _
      hws, ecnMayMark_snoc_nonsyn _ _ hsynx]
  have eReq : ecnRequired (inc.proto ++ [.received x] ++ proj rs) = ecnRequired inc.proto := by
    rw [cw_list ecnRequired (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.ecnRequired_cw true t p) _ _
      hws, ecnRequired_snoc_nonsyn _ _ hsynx]
  have ePs : peerSyn (inc.proto ++ [.received x] ++ proj rs) = peerSyn inc.proto := by
    rw [cw_list peerSyn (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.peerSyn_cw true t p) _ _ hws,
      peerSyn_snoc_nonsyn _ _ hsynx]
  have eEce : eceOn (inc.proto ++ [.received x] ++ proj rs) =
      (if x.d.ceHonored then true
       else if x.seg.header.flags.cwr && x.d.action == .process then false
       else eceOn inc.proto) := by
    rw [cw_list eceOn (fun t p => TcpLayerTopTimersTickRtoRmiQuiet.eceOn_cw true t p) _ _ hws,
      TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
  have eCwr : (proj rs = [] → cwrPending inc.agreed (inc.proto ++ [.received x] ++ proj rs) =
        cwrPending inc.agreed inc.proto) ∧
      (∀ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] →
        cwrPending inc.agreed (inc.proto ++ [.received x] ++ proj rs) = true) := by
    refine ⟨fun h0 => ?_, fun rs0 t hrs0 => ?_⟩
    · rw [h0, List.append_nil, TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_received]
    · rw [hrs0, TcpLayerTopDataRfc.proj_append,
        show proj [Entry.wire (Event.cwndReduced t) (Message := Msg)] = [.cwndReduced t] from rfl,
        ← List.append_assoc, TcpLayerTopCloseArriveOpenFinRfc.cwrPending_snoc_cwndReduced]
  refine ⟨by rw [eEct]; exact o1, by rw [eMay]; exact o2, by rw [eReq, ePs]; exact o3, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- ECN-Echo owed
    rw [eEce, hece, hact]
    by_cases hce : x.d.ceHonored = true
    · simp [hce]
    · simp only [hce, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true]
      cases hcwr : x.seg.header.flags.cwr
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact o4
      · cases hon : ecnOn c
        · have hoff' : c.agreed.ecn = .Off := by
            unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
          simp [hoff hoff']
        · simp
  · -- CWR owed
    intro hp
    rcases hcase with ⟨h0, hc1, -⟩ | ⟨rs0, t, hrs0, hc1, -, -⟩
    · rw [hc1]; rw [eCwr.1 h0] at hp; exact o5 hp
    · exact hc1
  · intro hc hev
    rw [eEct] at hev
    rcases hcase with ⟨h0, hc1, -⟩ | ⟨rs0, t, hrs0, -, -, -⟩
    · rw [eCwr.1 h0]; rw [hc1] at hc; exact o6 hc hev
    · exact eCwr.2 rs0 t hrs0
  · -- the reduced window
    intro hg
    rcases hcase with ⟨-, -, hc2⟩ | ⟨rs0, t, hrs0, -, -, hsig⟩
    · rw [hc2] at hg
      have h0 := o7 hg
      rw [show entries inc.log ++ Entry.received x m :: rs =
        (entries inc.log ++ [Entry.received x m]) ++ rs by simp]
      apply reducedThisWindow_append_quiet _ _ _ hrs
      rw [reducedThisWindow_snoc_rx_same _ _ _ _ (by rw [hproj]; exact hun)]
      exact h0
    · rw [hrs0, show entries inc.log ++ Entry.received x m :: (rs0 ++ [Entry.wire (.cwndReduced t)]) =
        (entries inc.log ++ Entry.received x m :: rs0) ++ [Entry.wire (.cwndReduced t)] by simp]
      exact reducedThisWindow_snoc_cut _ _ _ (Or.inl ⟨⟨t, rfl⟩, hsig⟩)
  · -- the ECN-Echo timer
    intro hn' i y my hi hpr hecey hmay hred cv hcv hcw hnote
    have hlen := (entries inc.log).length
    by_cases hlt : i < (entries inc.log).length
    · have hi' : (entries inc.log)[i]? = some (.received y my) := by
        rw [List.getElem?_append_left hlt] at hi; exact hi
      have htake : (entries inc.log ++ Entry.received x m :: rs).take i = (entries inc.log).take i :=
        List.take_append_of_le_length (le_of_lt hlt)
      rw [htake] at hmay hred hcv
      rw [TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction _ _ _ _ rs rfl hlt]
      obtain ⟨h1, h2⟩ := o9 hntw i y my hi' hpr hecey hmay hred cv hcv hcw
        (fun j hij hjlt e' hj => hnote j hij (by simp; omega) e'
          (by rw [List.getElem?_append_left hjlt]; exact hj))
      refine ⟨hhold h1, le_trans h2 ?_⟩
      exact_mod_cast hmono h1
    · have hge : (entries inc.log).length ≤ i := Nat.le_of_not_lt hlt
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
        injection hi with hi
        injection hi with hxy hmy
        subst hxy hmy
        have htake : (entries inc.log ++ Entry.received x m :: rs).take (entries inc.log).length =
            entries inc.log := List.take_left' rfl
        rw [htake] at hmay hred hcv
        rw [hproj] at hmay
        -- an old log with a congestion record is established
        have hestL : established inc.agreed inc.proto = true := by
          cases hE : established inc.agreed inc.proto
          · rw [hcongL hE] at hcv; cases hcv
          · rfl
        have hestL1' := hestL1 hestL
        have hon : c.agreed.ecn = .On := o2 hmay
        have hng : ¬ (c.send.una.val < c.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) := by
          intro g; rw [o7 g] at hred; cases hred
        obtain ⟨⟨cv0, hcv0, hcw0, -, hsm0⟩, -⟩ := hm.cong_sync hft hestL
        rw [hcv] at hcv0
        injection hcv0 with hcv0
        subst hcv0
        have hfl : c.congestion.cwnd.val ≤ c.congestion.mss.val := by omega
        obtain ⟨hh, hr⟩ := hfloor hn' hecey hon hng hfl
        refine ⟨hh, ?_⟩
        -- the RTO in effect after the arrival and its reaction
        have hrto : rtoAtReaction tcpEndpointConfig.rto inc.agreed
            (entries inc.log ++ Entry.received x m :: rs) (entries inc.log).length =
            (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
          unfold rtoAtReaction
          generalize hn : reactionEnd (entries inc.log ++ Entry.received x m :: rs)
            (entries inc.log).length = n
          have hn1 : (entries inc.log).length + 1 ≤ n := by
            rw [← hn]; unfold reactionEnd; dsimp only; omega
          obtain ⟨k, hk⟩ : ∃ k, n - (entries inc.log).length = k + 1 :=
            ⟨n - (entries inc.log).length - 1, by omega⟩
          rw [List.take_append, List.take_of_length_le (by omega), hk, List.take_succ_cons,
            show entries inc.log ++ Entry.received x m :: List.take k rs =
              (entries inc.log ++ [Entry.received x m]) ++ List.take k rs by simp]
          rw [(rto_append_quiet _ _ _ _ (by
              rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received, hproj]; exact hestL1')
            (fun e he => hrs e (List.mem_of_mem_take he))).1]
          rw [TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _
            (by rw [hproj]; exact hestL) trivial]
        rw [hrto, hxt]
        have bound : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
            (c.rtt.rto.val : Rat) := by
          have read := (hm.rto_sync hft).1
          linarith
        have hstep :
            min ((c.now.val : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto)
              (seq.FAR.val : Rat) ≤
            min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) :=
          min_le_min_right (seq.FAR.val : Rat) (add_le_add (le_refl (c.now.val : Rat)) bound)
        exact hstep.trans hr
      · exfalso
        obtain ⟨j, rfl⟩ : ∃ j, i = (entries inc.log).length + 1 + j := ⟨i - (entries inc.log).length - 1, by omega⟩
        rw [TcpLayerTopDataGeneralGoSameAckCong.get_after_arrival] at hi
        exact quietEntry_not_received (hrs _ (List.mem_of_getElem? hi)) y my rfl
  · -- the reduction window's offsets (RFC 3168 section 6.1.2)
    rcases hcase with ⟨h0, -, hc2⟩ | ⟨rs0, t, hrs0, -, hru2, hsig⟩
    · have hlrx : lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m]) =
          lastReductionOffset inc.agreed (entries inc.log) := by
        unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl
      have hsrx : sentNew inc.agreed (entries inc.log ++ [Entry.received x m]) =
          sentNew inc.agreed (entries inc.log) :=
        TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)
      have hack : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj rs) =
          ackedStreamOffset inc.agreed inc.proto := by
        rw [h0, List.append_nil, TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received]
        simp only [hun, TcpProtoSpec.SendStream.lt32_self, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
      obtain ⟨hs0, hl0⟩ := reductionOffsets_append_quiet inc.agreed
        (entries inc.log ++ [Entry.received x m]) rs hrs
      rw [show entries inc.log ++ Entry.received x m :: rs =
        (entries inc.log ++ [Entry.received x m]) ++ rs by simp]
      rcases hl0 with hkeep | hset
      · exact TcpLayerTopInv.reductionWindow_keep ⟨o10.1, marker, o10.2.2⟩ (hkeep.trans hlrx) (hs0.trans hsrx) hack
          rfl rfl (by rw [hc2]) rfl (fun g => g.imp id (fun h => absurd h hsyn')) (by rw [hiss])
      · have hl' : lastReductionOffset inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ rs) =
            some (sentNew inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ rs)) := by
          rw [hset, hs0]
        refine ⟨fun _ => ⟨_, hl', fun _ => Or.inl (Nat.le_refl _), fun _ => Nat.le_refl _⟩,
          by rw [hc2]; exact marker, fun g off hoff => ?_⟩
        -- the reduction marker at a reduction the reaction records at the data sent so far
        have g0 : c.agreed.ecn = .On ∨ c.state = .SynSent := g.imp id (fun h => absurd h hsyn')
        rw [hl'] at hoff
        obtain rfl := Option.some.inj hoff
        rw [hc2, hiss, hs0.trans hsrx]
        have hset' : lastReductionOffset inc.agreed (entries inc.log ++ [Entry.received x m] ++ rs) =
            some (sentNew inc.agreed (entries inc.log)) := by
          rw [hset, hsrx]
        by_cases hold : lastReductionOffset inc.agreed (entries inc.log) =
            some (sentNew inc.agreed (entries inc.log))
        · exact o10.2.2 g0 _ hold
        · -- with ECN on the quiet reaction moves no reduction (`lastReductionOffset_quiet_keep`)
          have hon : c.agreed.ecn = .On := g.resolve_right hsyn'
          obtain ⟨hloss, hdrop⟩ := hquietRed h0 hon
          exact absurd ((lastReductionOffset_quiet_keep hm hft hrs h0 (hin h0) hloss hdrop).symm.trans
            hset') hold
    · obtain ⟨hcv1, hcv2⟩ := hcov rs0 t hrs0
      rw [hrs0, show entries inc.log ++ Entry.received x m :: (rs0 ++ [Entry.wire (.cwndReduced t)]) =
        (entries inc.log ++ Entry.received x m :: rs0) ++ [Entry.wire (.cwndReduced t)] by simp]
      refine TcpLayerTopInv.reductionWindow_at_sent ?_ (hru2.trans ceiling)
        (by rw [hiss]; exact Nat.max_le.mpr ⟨hcv2, by omega⟩)
      rw [lastReductionOffset_snoc_cut _ _ _ (Or.inl ⟨⟨t, rfl⟩, hsig⟩),
        TcpLayerTopCloseArriveOpenFinRfc.sentNew_snoc_nonSent _ _ _ (fun s m h => by cases h)]

#print axioms same_ack_ecn_sync_open

/-- `same_ack_ecn_sync_open` on an ESTABLISHED row that stays ESTABLISHED. -/
theorem same_ack_ecn_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hact : x.d.action = .process) (hsynx : x.seg.header.flags.syn = false)
    (hun : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una)
    (hxt : x.t = c.now.val)
    (hrs : ∀ e ∈ rs, QuietEntry e)
    (hagr : c'.agreed = c.agreed) (huna : c'.send.una = c.send.una)
    (hmax : c'.send.max = c.send.max) (hfin : c'.send.fin = c.send.fin) (hsyn' : c'.state ≠ .SynSent)
    (sent : c.send.iss.val < c.send.max.val)
    (hece : c'.ecn.ece_owed =
      (if x.d.ceHonored = true then true
       else if (ecnOn c && x.seg.header.flags.cwr) = true then false else c.ecn.ece_owed))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hcase : (proj rs = [] ∧ c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) ∨
      (∃ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] ∧ c'.ecn.cwr_owed = true ∧
        c'.ecn.reduced_until.val ≤ c.send.max.val ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: rs0) = true))
    (hhold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true)
    (hmono : c.ecn.timer_hold = true →
      c.timers.retransmit.val ≤ c'.timers.retransmit.val)
    (hfloor : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ (c.send.una.val < c.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
      c.congestion.cwnd.val ≤ c.congestion.mss.val →
      c'.ecn.timer_hold = true ∧
        min ((c.now.val : Rat) + (c.rtt.rto.val : Rat)) (seq.FAR.val : Rat) ≤
          (c'.timers.retransmit.val : Rat))
    (hiss : c'.send.iss = c.send.iss)
    (hcov : ∀ rs0 t, rs = rs0 ++ [.wire (.cwndReduced t)] →
      c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val ∧
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val)
    (hin : proj rs = [] → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val)
    (hquietRed : proj rs = [] → c.agreed.ecn = .On →
      (∀ t y, Entry.lossDetected t y ∉ rs) ∧
      ∀ i t cv pc, rs[i]? = some (Entry.congestion t cv) →
        congestionNow (entries inc.log ++ Entry.received x m :: rs.take i) = some pc →
        cv.cwnd < pc.cwnd →
        (∀ k < i, ∀ t' cv', rs[k]? ≠ some (Entry.congestion t' cv')) ∧
        (inRecovery inc.agreed (entries inc.log) = true ∨
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
        sackAgreed inc.proto = true) :
    Fld.ecn_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: rs)) := by
  exact same_ack_ecn_sync_open hm hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
    (fun h => by rw [hestL] at h; cases h) (fun _ => hestL1) hact hsynx hun
    hxt hrs hagr huna hmax hfin sent hece hoff hcase hhold hmono (fun _ => hfloor)
    hiss hsyn' hcov hin hquietRed

#print axioms same_ack_ecn_sync

end Spec

/-! ## `ecn_sync` on the same-ACK slice -/

section Slice

open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact QuietEntry)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem ece_bit (f : U8) : ((f &&& arrive.ECE) != 0#u8) = (TcpProtoSpec.Flags.ofNat f.val).ece := by
  have h1 := TcpLayerTopCloseArriveSpec.arrive_has_spec f arrive.ECE
  rw [TcpLayerArrive.has_bit f arrive.ECE 6 (by simp [arrive.ECE])] at h1
  exact (TcpLayerArrive.ok_inj h1).symm

/-- **On a row that takes text the data end passes ISS** (RFC 3168 section
6.1.2, for the reduction marker at a new reduction): with no FIN sent (ESTABLISHED
has none, `RowsInv.est_fin_none`) the data end is SND.MAX, at least SND.UNA, which
passes ISS; with our FIN sent at `at'` (FIN-WAIT-1, FIN-WAIT-2) the data end is
SND.MAX - 1 ≥ `at'` > ISS (`RowReads.FinPastIss`). -/
theorem same_ack_iss_lt_data_end {c : conn.Conn B E}
    (hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val)
    (hiu : c.send.iss.val < c.send.una.val) (hum : c.send.una.val ≤ c.send.max.val) :
    c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val := by
  cases hf : c.send.fin with
  | Sent at' =>
    rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]
    have := hsfin at' hf
    omega
  | None | Queued =>
    rw [TcpLayerTier1.eceDataEnd_of_not_sent (fun x hx => by rw [hf] at hx; cases hx)]
    omega

/-- `same_ack_ecn_sync_slice` for any receive tail that keeps the send state, the agreement and the
retransmission timer of the row `c2` the ACK check left and takes the tail's ECN steps. -/
theorem same_ack_ecn_sync_slice_tail (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg)
    (hsyn : x.seg.header.flags.syn = false)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hfin : x.seg.header.flags.fin = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (vsend : c'.send = c2.send) (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit)
    (est2 : c2.state = c.state) (hsyn' : c'.state ≠ .SynSent)
    (hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hes : ∀ e ∈ es, QuietEntry e)
    (hshape : (proj es = [] ∧ ¬ eceCut c sg ∧ ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
        c.agreed.ecn = .Off) ∧
        (¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
          c2.congestion.recovery = c.congestion.recovery ∨ c.agreed.ecn = .Off)) ∨
      (∃ es0 t, es = es0 ++ [.wire (.cwndReduced t)] ∧
        (eceCut c sg ∨ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg ∧
          c.agreed.ecn = .On) ∨
          (¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) ∧
            c2.congestion.recovery ≠ c.congestion.recovery ∧ c.agreed.ecn = .On)) ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: es0) = true))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hquietRed : proj es = [] → c.agreed.ecn = .On →
      (∀ t y, Entry.lossDetected t y ∉ es) ∧
      ∀ i t cv pc, es[i]? = some (Entry.congestion t cv) →
        congestionNow (entries inc.log ++ Entry.received x m :: es.take i) = some pc →
        cv.cwnd < pc.cwnd →
        (∀ k < i, ∀ t' cv', es[k]? ≠ some (Entry.congestion t' cv')) ∧
        (inRecovery inc.agreed (entries inc.log) = true ∨
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
        sackAgreed inc.proto = true) :
    Fld.ecn_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  obtain ⟨ragr, runa, rmax, rfin, rst, rece, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ :=
    same_ack_ecn_row_tail (x := x) lwB lwE env hseg hgo hest hkf1 hfin hnoadv vsend tagr tecn sameTimer
      est2
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (by rw [env.snd_una]; exact hnoadv)
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsat : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val =
      min (c.now.val + c.rtt.rto.val) seq.FAR.val := by
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
      TcpLayerTopDataGeneralGo.connRtoU64_val_far]
    by_cases fits : c.rtt.rto.val ≤ seq.FAR.val
    · rw [Nat.min_eq_left fits]
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fits)),
        Nat.min_eq_right (Nat.le_add_left _ _),
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_ge fits) (Nat.le_add_left _ _))]
  -- the reduction marker's row facts (clause 11)
  have hissK : c'.send.iss = c.send.iss :=
    same_ack_iss_kept lwB lwE env hseg hgo hnoadv vsend
  have hdeI : c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val :=
    same_ack_iss_lt_data_end hsfin hiu env.una_le_max
  have hcovS : ∀ rs0 t, es = rs0 ++ [.wire (.cwndReduced t)] →
      c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val ∧
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c'.ecn.reduced_until.val := by
    intro rs1 t1 hrs1
    refine ⟨hdeI, ?_⟩
    rcases hshape with ⟨h0, -, -⟩ | ⟨es0, t, -, hcut, -⟩
    · rw [hrs1, TcpLayerTopDataRfc.proj_append,
        show proj [Entry.wire (Event.cwndReduced t1) (Message := Msg)] = [.cwndReduced t1] from rfl]
        at h0
      simp at h0
    · rcases hcut with hc | ⟨ack, first, hon⟩ | ⟨hnf, hrc, hon⟩
      · exact (r3 hc).2.1
      · rw [(r5 ⟨ack, first⟩ hon).2]
        exact TcpLayerTier1.eceDataEnd_le_max c.send
      · rw [((r13 hrc hnf).2.1 hon).2]
        exact TcpLayerTier1.eceDataEnd_le_max c.send
  have hinS : proj es = [] → x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      c.send.una.val < c.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val := by
    intro hp hece hon
    rcases hshape with ⟨-, hnc, -⟩ | ⟨es0, t, hes0, -, -⟩
    · by_contra hng
      have hb : eceBlock c sg = true := by
        unfold eceBlock ecnOn
        rw [hon, ece_bit, ← hfl]
        simp [hece]
      exact hnc ⟨hb, hng⟩
    · rw [hes0, TcpLayerTopDataRfc.proj_append,
        show proj [Entry.wire (Event.cwndReduced t) (Message := Msg)] = [.cwndReduced t] from rfl]
        at hp
      simp at hp
  apply same_ack_ecn_sync hm hft hest hestL hestL1 hact hsyn hun hxt hes ragr runa rmax rfin hsyn'
    (hiu.trans_le env.una_le_max) ?_ hoff ?_ r7 r11 ?_ hissK hcovS hinS hquietRed
  · -- ECN-Echo owed
    rw [rece, hceh, hfl]
    have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
      unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
    rw [hb]
  · -- CWR owed and the reduced window
    rcases hshape with ⟨h0, hnc, hfoff, hrec⟩ | ⟨es0, t, hes0, hcut, hsig⟩
    · left
      refine ⟨h0, ?_⟩
      by_cases hF : x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg
      · exact r6 hF (hfoff hF)
      · by_cases hk : c2.congestion.recovery = c.congestion.recovery
        · exact r4 hnc hF hk
        · exact (r13 hk hF).2.2 ((hrec hF).resolve_left hk)
    · right
      have hpair : c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until.val ≤ c.send.max.val := by
        rcases hcut with hc | ⟨ack, first, hon⟩ | ⟨hnf, hrc, hon⟩
        · exact ⟨(r3 hc).1, (r3 hc).2.2⟩
        · obtain ⟨owed, marker⟩ := r5 ⟨ack, first⟩ hon
          rw [marker]
          exact ⟨owed, Nat.le_refl _⟩
        · obtain ⟨owed, marker⟩ := (r13 hrc hnf).2.1 hon
          rw [marker]
          exact ⟨owed, Nat.le_refl _⟩
      exact ⟨es0, t, hes0, hpair.1, hpair.2, hsig⟩
  · -- the ECN-Echo at one segment holds new data and resets the timer
    intro hece hon hng hcw
    have hb : eceBlock c sg = true := by
      unfold eceBlock ecnOn
      rw [hon, ece_bit, ← hfl]
      simp [hece]
    have hc : eceCut c sg := ⟨hb, hng⟩
    obtain ⟨hh, hr, -⟩ := r9 hc hcw
    refine ⟨hh, ?_⟩
    rw [hsat] at hr
    exact_mod_cast hr

#print axioms same_ack_ecn_sync_slice_tail

/-- `RowMatchesInc.ecn_sync` of the processed row on the same-ACK slice, for
the record's new log `inc.log ++ .received x m :: rs` with a quiet reaction
`rs` that records `cwndReduced` last exactly when the run owes CWR anew: on a
`handle_ece` cut (`eceCut`) or a fast retransmit with ECN on. The row facts
come from `same_ack_ecn_row`. `hoff`: a row with ECN off owes no ECN-Echo.
The pacing bound is capped at `seq.FAR`. -/
theorem same_ack_ecn_sync_slice (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {es : List (Entry Msg)}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hes : ∀ e ∈ es, QuietEntry e)
    (hshape : (proj es = [] ∧ ¬ eceCut c sg ∧ ((x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
        c.agreed.ecn = .Off) ∧
        (¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) →
          c2.congestion.recovery = c.congestion.recovery ∨ c.agreed.ecn = .Off)) ∨
      (∃ es0 t, es = es0 ++ [.wire (.cwndReduced t)] ∧
        (eceCut c sg ∨ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg ∧
          c.agreed.ecn = .On) ∨
          (¬ (x.seg.header.ack = UInt32.ofNat c.send.una.val ∧ SameAckFirst c sg) ∧
            c2.congestion.recovery ≠ c.congestion.recovery ∧ c.agreed.ecn = .On)) ∧
        congestionSignal inc.agreed (entries inc.log ++ Entry.received x m :: es0) = true))
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hquietRed : proj es = [] → c.agreed.ecn = .On →
      (∀ t y, Entry.lossDetected t y ∉ es) ∧
      ∀ i t cv pc, es[i]? = some (Entry.congestion t cv) →
        congestionNow (entries inc.log ++ Entry.received x m :: es.take i) = some pc →
        cv.cwnd < pc.cwnd →
        (∀ k < i, ∀ t' cv', es[k]? ≠ some (Entry.congestion t' cv')) ∧
        (inRecovery inc.agreed (entries inc.log) = true ∨
          (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
        sackAgreed inc.proto = true) :
    Fld.ecn_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  obtain ⟨view, -, -, sameTimer, est2, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, -, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  exact same_ack_ecn_sync_slice_tail (hsyn' := by rw [vstate, est2]; exact TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest) (hsfin := hsfin) lwB lwE env hm hseg hsyn hgo hest hkf1 hfin hnoadv vsend tagr tecn
    sameTimer est2 hiu hact hceh hxt hestL1 hes hshape hoff hquietRed

#print axioms same_ack_ecn_sync_slice

/-- On the same-ACK quiet slice (ESTABLISHED, SEG.ACK ≤ SND.UNA, no fast retransmit: `hquiet`, no
SACK entry: `hrec`) with no ECN-Echo cut, a cwnd drop by the ACK check falls in SACK loss recovery:
the duplicate stage lowers cwnd only through `sack_recovery` (`congestion::sack_window`,
congestion.rs) in SACK fast recovery, since the fast-recovery raise is capped at LARGEST_WINDOW
(`hcwL`, RowReads.cwnd_le_largest). Witness tests/loss_entry_window.rs
`ece_duplicate_ack_in_sack_recovery_lowers_cwnd`; the capped CUBIC run holds on the ceiling. -/
theorem same_ack_quiet_drop_sack (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → ¬ SameAckFirst c sg)
    (hrec : c2.congestion.recovery = c.congestion.recovery)
    (hcwL : c.congestion.cwnd.val ≤ 1073725440)
    (hnc : ¬ eceCut c sg)
    (hlt : c2.congestion.cwnd.val < c.congestion.cwnd.val) :
    (inRecovery inc.agreed (entries inc.log) = true ∨
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
    sackAgreed inc.proto = true := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨position, lifted, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, -, e1cong, e1una, e1max, e1fin, -, -, -,
      hecev, hcall, hskip, -, s2una, -, s2has, s2last, -, hdup0, hnodup0, hk30, -, -⟩ :=
    same_ack_ecn_walk lwE env.sacked hlim env.cong (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo lifted unadvanced
  -- no cut: `handle_ece` leaves the old congestion state
  have hs2 : s2.congestion = c.congestion :=
    same_ack_handle_ece_cong e1ecn e1cong e1una e1max e1fin hecev hcall hskip hnc
  -- the duplicate stage keeps the recovery state and lowers cwnd only in SACK fast recovery
  have hstage : s3.congestion.recovery = c.congestion.recovery ∧
      (s3.congestion.cwnd.val < c.congestion.cwnd.val →
        c.send.iss.val < c.send.una.val ∧
        c.congestion.recovery = .Fast ∧ c.congestion.repair = .Sack) := by
    by_cases dup : position = c.send.una ∧ (sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val)
    · have run := hdup0 dup.1 dup.2
      have hmss2 : s2.congestion.mss.val ≤ 65535 := by rw [hs2]; exact env.cong.1
      by_cases hw : s2.has_rx_ack_window = true ∧ s2.last_rx_ack_window = sg.window
      · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard s2.congestion s2.send.una := by
          intro hg
          apply hquiet (same.mpr dup.1)
          have hg' : TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una := by
            rw [← hs2, ← s2una]; exact hg
          exact ⟨dup.2.1, dup.2.2.2.1, ⟨s2has.symm.trans hw.1, s2last.symm.trans hw.2, hg'⟩,
            dup.2.2.2.2⟩
        obtain ⟨hq, -, -, -, hdrop, -⟩ :=
          TcpLayerTopDataGeneralGoReactCong.duplicate_quiet_same_window hmss2 hw.1 hw.2 hng run
        rw [hs2] at hq hdrop
        have erec := congrArg congestion.Congestion.recovery hq.1
        exact ⟨erec, fun hl =>
          ⟨dup.2.2.2.2, hdrop (by rw [Nat.min_eq_left hcwL]; exact hl)⟩⟩
      · have moved : s2.incarnation.has_rx_ack_window = false ∨
            s2.incarnation.last_rx_ack_window ≠ sg.window := by
          cases hh : s2.incarnation.has_rx_ack_window
          · exact Or.inl rfl
          · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
        have fr := TcpLayerTopDataGeneralGoReactCong.duplicate_window_changed_frame moved run
        have erec := congrArg congestion.Congestion.recovery fr.2.1
        refine ⟨by rw [← hs2]; exact erec, fun hl => ?_⟩
        have hl2 : s3.congestion.cwnd.val < s2.congestion.cwnd.val := by rw [hs2]; exact hl
        have hrep := fr.2.2.1.2 hl2
        rw [hs2] at hrep
        refine ⟨dup.2.2.2.2, ?_, hrep⟩
        by_contra hnf
        have e := fr.1 (fun h => hnf (by rw [← hs2]; exact h))
        rw [e] at hl2
        exact Nat.lt_irrefl _ hl2
    · have e := hnodup0 (fun hA hq => dup ⟨hA, hq⟩)
      rw [e, hs2]
      exact ⟨rfl, fun hl => absurd hl (Nat.lt_irrefl _)⟩
  -- no SACK entry (`hrec`): the ACK check's congestion state is the duplicate stage's
  have hc2 : c2.congestion = s3.congestion := by
    rcases hk30 with (⟨-, h⟩ | hent) | ⟨hcl, -⟩
    · exact h
    · exfalso
      have e1 := hent.2.2.2.1
      have e2 := hent.2.2.2.2
      rw [hrec] at e2
      rw [hstage.1, e2] at e1
      cases e1
    · rcases hest with e | e | e <;> rw [e] at hcl <;> cases hcl
  rw [hc2] at hlt
  obtain ⟨hiu, hfast, hsack⟩ := hstage.2 hlt
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  exact ⟨(hm.cong_sync hft hestL).2.2.2.2.2.1.mp hfast,
    hm.sack_agreed_of_repair hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
      (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
      hestL hsack⟩

/-- `same_ack_ecn_sync_quiet` for any receive tail that keeps the send state, the agreement and the
retransmission timer of the row `c2` the ACK check left and takes the tail's ECN steps. -/
theorem same_ack_ecn_sync_quiet_tail (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {u : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg)
    (hsyn : x.seg.header.flags.syn = false)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hfin : x.seg.header.flags.fin = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (vsend : c'.send = c2.send) (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit)
    (est2 : c2.state = c.state) (hsyn' : c'.state ≠ .SynSent)
    (hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → ¬ SameAckFirst c sg)
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    (hrec : c2.congestion.recovery = c.congestion.recovery)
    (vcong : c'.congestion = c2.congestion) (hcwL : c.congestion.cwnd.val ≤ 1073725440) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' x.t (decide (eceCut c sg))))) := by
  obtain ⟨-, -, -, -, -, -, r3, -⟩ :=
    same_ack_ecn_row_tail (x := x) lwB lwE env hseg hgo hest hkf1 hfin hnoadv vsend tagr tecn sameTimer
      est2
  -- `hquietRed`: the old log's congestion values are the row's (`cong_sync`); a drop without a cut
  -- is the ACK check's (`vcong`), placed in SACK loss recovery by `same_ack_quiet_drop_sack`
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hcongL : ∀ pc, congestionNow (entries inc.log) = some pc →
      pc.cwnd = c.congestion.cwnd.val := by
    intro pc hpc
    obtain ⟨⟨c0, h0, hcw, -⟩, -⟩ := hm.cong_sync hft hestL
    rw [h0] at hpc
    cases hpc
    exact hcw
  refine same_ack_ecn_sync_slice_tail (hsyn' := hsyn') (hsfin := hsfin) lwB lwE env hm hseg hsyn hgo hest hkf1 hfin hnoadv vsend tagr tecn
    sameTimer est2 hiu hact hceh hxt hestL1
    (TcpLayerTopDataGeneralGoSameAckReact.urgent_quiet_entries x.t u _
      (TcpLayerTopDataGeneralGoSameAckReact.quietReaction_quiet c c' x.t _)) ?_ hoff
    (fun hp _ => quietReaction_quietRed rfl hcongL (fun hd hlt =>
      same_ack_quiet_drop_sack lwB lwE env hm hseg hgo hest hnoadv hquiet hrec hcwL
        (of_decide_eq_false hd) (by rw [vcong] at hlt; exact hlt)) hp)
  by_cases hc : eceCut c sg
  · right
    have hne : ¬ (c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) := by
      rintro ⟨-, -, hru⟩
      apply hc.2
      exact Or.inr (hru ▸ (r3 hc).2.1)
    have hece : x.seg.header.flags.ece = true := by
      have hb := hc.1
      unfold eceBlock at hb
      simp only [Bool.and_eq_true] at hb
      rw [hseg.flags, ← ece_bit]; exact hb.2
    have hsig : congestionSignal inc.agreed (entries inc.log ++ Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩])) = true := by
      unfold congestionSignal
      rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
          (fun e he => by
            rcases List.mem_append.mp he with he | he
            · cases u with
              | none => rw [TcpLayerTopDataProcBurst.optEntry_none] at he; cases he
              | some n =>
                rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
                rw [he]; rfl
            · rw [List.mem_singleton] at he; rw [he]; rfl)]
      have hmk : ecnMayMark (proj (entries inc.log)) = true := hmay hc
      simp [hact, hece, hmk, TcpLayerTopDataProcTail.take_append_head_react]
    refine ⟨TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
      [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
        c'.congestion.mss.val⟩], x.t, ?_, Or.inl hc, hsig⟩
    unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
    simp only [hne, ↓reduceIte, decide_eq_true hc]
    cases u <;> rfl
  · left
    refine ⟨?_, hc, fun first => (hquiet first.1 first.2).elim, fun _ => Or.inl hrec⟩
    rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataGeneralGoReact.urgent_proj, List.nil_append]
    unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction
    rw [decide_eq_false hc]
    split <;> rfl

#print axioms same_ack_ecn_sync_quiet_tail

/-- `ecn_sync` on the same-ACK slice when the arrival starts no fast
retransmit, for the record's new log with the optional urgent report `u` and
`quietReaction` after the receive, whose `cwndReduced` is recorded exactly on
a `handle_ece` cut. -/
theorem same_ack_ecn_sync_quiet (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {u : Option Nat}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → ¬ SameAckFirst c sg)
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    (hrec : c2.congestion.recovery = c.congestion.recovery)
    (hcwL : c.congestion.cwnd.val ≤ 1073725440) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' x.t (decide (eceCut c sg))))) := by
  obtain ⟨view, -, -, sameTimer, est2, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  exact same_ack_ecn_sync_quiet_tail (hsyn' := by rw [vstate, est2]; exact TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest) (hsfin := hsfin) (u := u) lwB lwE env hm hseg hsyn hgo hest hkf1 hfin hnoadv vsend tagr
    tecn sameTimer est2 hiu hact hceh hxt hestL1 hoff hquiet hmay hrec vcong hcwL

#print axioms same_ack_ecn_sync_quiet

/-- `ecn_sync` on the same-ACK slice when the arrival starts fast retransmit or
a SACK entry into fast recovery (RFC 6675 section 5; `hloss`: the third duplicate
ACK, or no third duplicate and the recovery state changed), for the record's new log
with `lossSuffix` after the receive, whose `cwndReduced` is recorded exactly when ECN
is on. -/
theorem same_ack_ecn_sync_loss (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {u : Option Nat}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hceh : x.d.ceHonored = (ce && ecnOn c))
    (hxt : x.t = c.now.val)
    (hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hloss : SameAckFirst c sg ∨
      (¬ SameAckFirst c sg ∧ c2.congestion.recovery ≠ c.congestion.recovery)) :
    Fld.ecn_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c' x.t (ecnOn c)))) := by
  refine same_ack_ecn_sync_slice (hsfin := hsfin) lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo
    hrun hest hkf1 hrfin hgeometry hfin hverd hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hiu hact hceh hxt hestL1
    (TcpLayerTopDataGeneralGoSameAckReact.urgent_quiet_entries x.t u _
      (TcpLayerTopDataGeneralGoSameAckReact.lossSuffix_quiet c c' x.t _)) ?_ hoff
    ?_
  rotate_left
  · -- with ECN on the loss reaction records `cwndReduced`, so `hquietRed` is vacuous
    intro h0 hon
    have hon' : ecnOn c = true := by unfold ecnOn; simp [hon]
    rw [hon', TcpLayerTopDataRfc.proj_append, TcpLayerTopDataGeneralGoReact.urgent_proj,
      List.nil_append,
      show proj (TcpLayerTopDataGeneralGoReact.lossSuffix c c' x.t true : List (Entry Msg)) =
        [.cwndReduced x.t] from rfl] at h0
    cases h0
  cases hon : ecnOn c
  · left
    have hoff' : c.agreed.ecn = .Off := by
      unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
    refine ⟨?_, fun hc => ?_, fun _ => hoff', fun _ => Or.inr hoff'⟩
    · rw [TcpLayerTopDataRfc.proj_append, TcpLayerTopDataGeneralGoReact.urgent_proj, List.nil_append]
      rfl
    have := hc.1
    unfold eceBlock at this
    rw [hon] at this; cases this
  · right
    have hon' : c.agreed.ecn = .On := by
      unfold ecnOn at hon; cases h : c.agreed.ecn <;> simp_all
    have hsig : congestionSignal inc.agreed (entries inc.log ++ Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val),
            Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩])) = true := by
      unfold congestionSignal
      rw [show entries inc.log ++ Entry.received x m ::
          (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
            [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val),
              Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩]) =
          (entries inc.log ++ Entry.received x m ::
            TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n))) ++
            Entry.lossDetected x.t (UInt32.ofNat c.send.una.val) ::
              [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩] by simp,
        TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ _ rfl
          (fun e he => by rw [List.mem_singleton] at he; rw [he]; rfl)]
    refine ⟨TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
      [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val),
        Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩], x.t, by cases u <;> rfl, ?_, hsig⟩
    rcases hloss with hthird | ⟨hnf, hrc⟩
    · exact Or.inr (Or.inl ⟨hak, hthird, hon'⟩)
    · exact Or.inr (Or.inr ⟨fun h => hnf h.2, hrc, hon'⟩)

#print axioms same_ack_ecn_sync_loss

end Slice

/-! ## `owed_sync` on the same-ACK slice -/

section Owed

open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact quietReact_react)
open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj)
open TcpLayerSackInv (RunsInv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `RowMatchesInc.owed_sync` of the processed row on the same-ACK slice, for
the record's new log `inc.log ++ .received x m :: es` with a quiet reaction
`es`: the processed receive and its reaction owe nothing new
(`ended_and_owed_snoc_process_open`), the run keeps `ack_owed`
(`go_slice_arm`), SND.NXT and ISS, and without text it keeps RCV.NXT
(`go_slice_ecn_tail`). With text, RCV.NXT moves forward inside the offered
window, whose edge the run keeps, so an owed ACK stays at or below it
(`owedWindow_after_receive`). -/
theorem same_ack_owed_sync_slice (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {es : List (Entry Msg)}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hact : x.d.action = .process) (haccept : x.d.verdict = .accept)
    (hes : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e) :
    Fld.owed_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; unfold rowPhase; rcases hest with e | e | e <;> rw [e]
  obtain ⟨-, -, -, howed⟩ :=
    TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
      hact haccept hphase hm.not_ended
  obtain ⟨-, -, harm, -⟩ := TcpLayerTopDataGeneralGo.go_slice_arm lwB lwE env hm hwf hruns hroom
    hle hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨-, -, -, ⟨hmono, hcap, hedge'⟩, -⟩ := go_slice_ecn_tail lwB lwE env hm hwf hruns hroom
    hle hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  -- SND.NXT and ISS: the ACK check on a segment that advances no data keeps them
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom
      hle hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -⟩ := view
  obtain ⟨position, lifted, unadvanced, _⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ position.val ∧
      position.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  obtain ⟨-, -, -, -, -, -, -, -, -, iss2, -, -, next2, -⟩ := inside range
  simp only [Nat.not_lt.mpr unadvanced, ↓reduceIte] at next2
  dsimp only [Fld.holds]
  intro _ r hr
  have hagrI : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  rw [hagrI, TcpLayerTopDataGeneralGoAckObs.proto_procInc,
    TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _
      (cwndOnly_proj hes), howed] at hr
  rcases hm.owed_sync hft r hr with ⟨n, rfl, ha, -, hedge32⟩ | ⟨rfl, ha⟩ | ⟨rfl, hn⟩
  · refine Or.inl ⟨n, rfl, harm ha, ?_⟩
    rw [hedge']
    exact TcpLayerTopInv.owedWindow_after_receive n hedge32 hmono hcap
  · exact Or.inr (Or.inl ⟨rfl, harm ha⟩)
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    rw [vsend, next2, iss2]; exact hn

#print axioms same_ack_owed_sync_slice

end Owed

/-! ## The same-ACK host step with the reaction the run records -/

section Host

open TcpLayerTopFrame
open TcpLayerTopDataGeneralGoLog (procInc BurstEntry)
open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataGeneralGoHost
open TcpLayerTopDataGeneralGoSameAckReact


theorem same_ack_cubic_sync_quiet
    {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {u : Option Nat} {t : Nat} {reduced : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (issued : c.send.iss.val < c.send.una.val)
    (seg : SegRel sg x.seg)
    (noAdvance : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (congestion : c'.congestion = c2.congestion) (cc : c'.cc = c2.cc)
    (settings : TcpLayerTopDataGeneralGo.receiveSettings c' = TcpLayerTopDataGeneralGo.receiveSettings c)
    (iss : c'.send.iss = c.send.iss) (una : c'.send.una = c.send.una)
    (establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true) :
    Fld.cubic_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
        TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t reduced)) := by
  have four : HasFourTuple c.state := by
    rcases state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases state with h | h | h | h | h | h <;> rw [h] <;> exact nofun
  obtain ⟨_, lifted, old, _⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env seg noAdvance
  have kept (active : c'.cc.cubic.epoch_active = true) :
      c'.cc.cubic = c.cc.cubic ∧ c'.congestion.cwnd = c.congestion.cwnd ∧
      c'.congestion.recovery = c.congestion.recovery := by
    rw [cc] at active
    rw [cc, congestion]
    exact TcpLayerTopDataGeneralGoSameAckCong.same_or_older_ack_epoch env matched state issued run
      lifted old active
  have noNew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew
    rw [TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
      (by rw [env.snd_una]; exact noAdvance)]
    exact TcpProtoSpec.SendStream.lt32_self _
  let suffix :=
    TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
      TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t reduced
  have allReact : ∀ e ∈ suffix, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
    intro e member
    rcases List.mem_append.mp member with report | reaction
    · cases u
      · cases report
      · simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at report
        exact quietEntry_react (Or.inr ⟨_, _, report⟩)
    · exact quietReact_react (quietReaction_quiet c c' _ _ e reaction)
  have hestFull : established (procInc inc (Entry.received x m :: suffix)).agreed
      (procInc inc (Entry.received x m :: suffix)).proto = true := by
    change established inc.agreed (proj (entries (procInc inc _).log)) = true
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    change established inc.agreed (proj (entries inc.log ++ ([Entry.received x m] ++ suffix))) = true
    rw [← List.append_assoc]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react _ _ _ allReact
    rw [TcpProtoSpec.SendStream.proj_append]
    exact establishedRx
  exact TcpLayerTopDataGeneralGoSameAckCong.rowCubicSync_quiet_ack u matched four notTimeWait
    noNew hestFull (congrArg (fun r => r.2.1) settings) iss una kept

theorem same_ack_cubic_sync_loss
    {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc inc' : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {x : Rx}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (issued : c.send.iss.val < c.send.una.val)
    (seg : SegRel sg x.seg)
    (noAdvance : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (cc : c'.cc = c2.cc) (fast : c2.congestion.recovery = .Fast) :
    Fld.cubic_sync.holds lwB lwE l' nm' c' inc' := by
  intro _ _ active
  rw [cc] at active
  obtain ⟨_, lifted, old, _⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env seg noAdvance
  obtain ⟨epoch, _, recovery⟩ := TcpLayerTopDataGeneralGoSameAckCong.same_or_older_ack_epoch
    env matched state issued run lifted old active
  rw [epoch] at active
  have prior := (matched.cubic_sync
    (by rcases state with h | h | h | h | h | h <;> rw [h] <;> trivial)
    (by rcases state with h | h | h | h | h | h <;> rw [h] <;> exact nofun) active).2.2.1
  rw [fast] at recovery
  exact (prior recovery.symm).elim

/-- A property of every field but the eight `take_general_go_slice_react`
names follows from those eight. -/
theorem open_fields {P : Fld → Prop} (h1 : P .cong_sync) (h2 : P .ecn_sync) (h3 : P .owed_sync)
    (h4 : P .alive_sync) (h5 : P .ack_allowance_sync) (h6 : P .retrans_sync) (h7 : P .karn_sync)
    (h8 : P .retrans_timer_ge_lastSend) (hcubic : P .cubic_sync) :
    ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync → f ≠ .last_send_rto →
      f ≠ .kept_fin_backed → f ≠ .tw_retransmit_clear → f ≠ .settings_reads → f ≠ .crossing_offers →
      f ≠ .syn_recv_crossing_offer →
      P f := by
  intro f
  cases f <;> intros <;> first | assumption | contradiction


open TcpLayerTopDataGeneralGoSameAck

theorem quietReaction_time {B E : Type} (c c' : conn.Conn B E) (t : Nat) (reduced : Bool) :
    ∀ e ∈ TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' t reduced, e.time = t := by
  intro e he
  unfold TcpLayerTopDataGeneralGoSameAckCong.quietReaction at he
  split at he
  · cases he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · cases reduced
    · cases he
    · simp only [TcpLayerTopDataProcBurst.optCwnd, ↓reduceIte, List.mem_singleton] at he
      rw [he]; rfl

/-- The same-ACK host step (`take_general_go_slice_react`) on an arrival that
starts no fast retransmit (`hquietc`), against the record's log
with `quietReaction` after the receive (no entry when cwnd, ssthresh and
`reduced_until` are kept, else the congestion record of the row's values and
`cwndReduced` on a `handle_ece` cut, `eceCut`). Proved here: `cong_sync`
(`TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice`, with its
premise `hlatch`), `karn_sync` (`TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet`,
with `hstamps`: the run keeps the timestamp agreement),
`retrans_timer_ge_lastSend` and `ack_allowance_sync` (carried over the
reaction), `ecn_sync` (`same_ack_ecn_sync_quiet`, with `hoff`),
`owed_sync` (`same_ack_owed_sync_slice`).
Named: `hstep` (the reaction's endpoint rules; producer
`TcpLayerTopDataGeneralGoReactCong.same_ack_record_step`, or
`reactionStep_nil` when the reaction is empty), `halive`,
`hretrans`, `hrtimer_armed`. -/
theorem take_general_go_same_ack_quiet {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- the take path
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max now.val s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hingress : Lookup.discardsIngress arv = false)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    -- the arrival starts no fast retransmit; its reaction is `quietReaction`
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))
    -- an ECN-Echo cut answers a congestion signal: ECN was set up on the log
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    -- the quiet branch: no SACK entry into fast recovery, and the round count kept
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hcwL : c.congestion.cwnd.val ≤ 1073725440)
    (hsentKept : c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent)
    (hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key (TcpSegmentRfc.netOf netR)
        inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))))
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hlatch : TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg)) ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast)
    -- the fields of the processed row not proved here, one by one
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (_hclock : eceBlock c sg = true → c.now.val + c.rtt.rto.val < seq.FAR.val)
    (halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc')
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat))
    (contained : TcpLayerTopRowRecovery.RtoEst c inc) :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let es := procEv (slotRecordId at_ c) inc.pair x m ::
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, sameSettings, -, -, -, -, t_est⟩ :=
    go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept) hfin hverd hnoadv
      hce_back hbytes hdata samp hsamp
  rw [TcpLayerTopDataGeneralGo.keptPeerFin_toList_of_not_kept hnoKept, List.append_nil] at t_est
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, -, -, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h | h | h | h <;> rw [hest] at h <;> cases h
  have timer := same_ack_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes sameUna
  have hunack := go_slice_unack (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes
  -- `retrans_timer_ge_lastSend` and `ack_allowance_sync` against the arrival alone, carried
  -- over the reaction (`react_frame`, `react_kept`)
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer (fun _ => hrtimer_armed)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_ack_allowance_sync (x := x) hmatch0 hft (by rw [hest]; intro h; cases h)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl (by rw [hx]; rfl)
      hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    rw [show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hx]
    exact t_est
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m])
    ((TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg)))
    (fun e he => Or.inl (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he)) hest1
  have hsplit : inc' = Inc.appendOwn (procInc inc [Entry.received x m])
      ((TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val (decide (eceCut c sg))).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) := by
    rw [hl']; simp
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (u := none) (bufLaw laws)
      (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin hverd hbytes
      oldSynAcked rfl hnoadv hquietc hrecKept (Or.inl hsentKept) (decide (eceCut c sg)) hlatch
  have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    obtain ⟨view, _, _, _, _, _, _⟩ :=
      go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
        timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega)
        hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes
    simp only [ackView, Prod.mk.injEq] at view
    exact same_ack_cubic_sync_quiet (u := none) env hmatch0 (Or.inl hest) oldSynAcked
      (by rw [hx]; exact hseg) (by rw [hx]; exact hnoadv) hgo view.2.2.2.2.1 view.2.2.2.2.2.1
      sameSettings sameIss sameUna (by rw [hx]; exact t_est)
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := none) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin hverd hbytes hnoadv hquietc
      ⟨sameUna, sameMax⟩ (by rw [t_agr])
      (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  have hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have h1 := hest1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc] at h1
    simpa [proj, procInc] using h1
  have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact same_ack_ecn_sync_quiet (hsfin := fun at' h => by rw [hRows.est_fin_none at_ c hslot hest] at h; cases h) (u := none) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin hverd hbytes hnoadv oldSynAcked rfl rfl rfl hestL1 hoff
      (fun ack hf => hquietc ack ⟨hf.1, hf.2.1, hf.2.2.1⟩) hmay hrecKept hcwL
  have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin hverd hbytes hnoadv rfl hverd (fun e he => quietReact_react (quietReaction_quiet c c' _ _ e he))
  have keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := by
    subst hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, retained, -⟩ :=
      same_ack_ecn_row
        (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
        (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
        timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
        (Or.inl hnoKept) hfin hverd hbytes hnoadv
    exact retained
  exact take_general_go_slice_react hrel hR hRows hNB hDue hdec hsg hign hfind hslot hest hnow hquiet
    hfar hroute hgo hrun hcs_nm hmatch0 env harv hingress hdisc hce hrst hsyn hack hrfin hnoKept hfin hverd hurg
    hnoadv hce_back hnet m hlocal hret samp hsamp hfits hfresh _ (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) (fun e he => quietReaction_time c c' c.now.val (decide (eceCut c sg)) e he) hstep hx hinc' hl' hb
    keepHold (open_fields hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic) contained

#print axioms take_general_go_same_ack_quiet

/-- The same-ACK host step (`take_general_go_slice_react`) on the duplicate ACK
that starts fast retransmit (`hthird`), against the record's log with `lossSuffix` after the
receive (the loss of SND.UNA, the congestion record, `cwndReduced` when ECN
is on). Proved here: the reaction's endpoint rules
(`TcpLayerTopDataGeneralGoReact.go_slice_third_duplicate_step`), `cong_sync`
(`same_ack_cong_sync_slice_third`, with its premise `hbudget`), `karn_sync` (`same_ack_karn_third`), `retrans_timer_ge_lastSend`,
`ack_allowance_sync`, `ecn_sync` (`same_ack_ecn_sync_loss`, with `hoff`),
and `owed_sync` (`same_ack_owed_sync_slice`; no text, so RCV.NXT
stays). Named: `halive`, `hretrans`, `hrtimer_armed`, and the fresh loss's
`hnewreno` (NewReno's recovery end against the row's `recover`), `hlimited`
(Limited Transmit octets against `limited_sent`) and `hsmssCap`
(the row's SMSS within the endpoint's segment size cap after the receive). -/
theorem take_general_go_same_ack_third {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    -- the host before the call
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- the take path
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max now.val s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.incarnation.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends ce c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hingress : Lookup.discardsIngress arv = false)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    -- the arrival is the duplicate ACK that starts fast retransmit; its reaction is `lossSuffix`
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window)
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1)
    -- the fields of the processed row not proved here, one by one
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (_hclock : eceBlock c sg = true → c.now.val + c.rtt.rto.val < seq.FAR.val)
    (halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc')
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat))
    -- the fresh loss's NewReno recovery end and Limited Transmit octets
    (hnewreno : ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1)
    (hlimited : limitedSent inc.agreed (entries inc.log) ≤ c.send_cold.limited_sent.val)
    (hsmssCap : ∀ q, c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) (TcpSegmentRfc.netOf netR) inc.agreed
        (entries inc.log ++
          [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m]))
    (contained : TcpLayerTopRowRecovery.RtoEst c inc) :
    ∃ rows',
      let s' : Tcp M Bf Rn Rw Ow := { s with
        clock := c.now
        rows := rows'
        reports_owed := s.reports_owed || c.reports.pending || c'.reports.pending
        advice_owed := s.advice_owed || c.retrans.negative_advice_owed }
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let es := procEv (slotRecordId at_ c) inc.pair x m ::
        (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c))
      Tcp.take_general mem s netR bytes sy ce now = ok (.Row at_, s') ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows' at_ = ok (some c') ∧
      TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r l es t t ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      sameUna, sameMax, -, -, -, -, -, -, -, t_est⟩ :=
    go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept) hfin hverd (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
      hce_back hbytes hdata samp hsamp
  rw [TcpLayerTopDataGeneralGo.keptPeerFin_toList_of_not_kept hnoKept, List.append_nil] at t_est
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have timerWf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, recvLe, -, -, recvLimit, -, -, -, -, -, -,
    -, -, -, -, -, recvRoom, -⟩ := timerWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h | h | h | h <;> rw [hest] at h <;> cases h
  have timer := same_ack_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes sameUna
  have hunack := go_slice_unack (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
    timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
    (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin hverd hbytes
  -- `retrans_timer_ge_lastSend` and `ack_allowance_sync` against the arrival alone, carried
  -- over the reaction (`react_frame`, `react_kept`)
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer (fun _ => hrtimer_armed)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    same_ack_ack_allowance_sync (x := x) hmatch0 hft (by rw [hest]; intro h; cases h)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl (by rw [hx]; rfl)
      hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    rw [show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hx]
    exact t_est
  -- the row after the ACK check carries the congestion values the run leaves
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  have hc2 : TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val (ecnOn c) =
      TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c) := by
    unfold TcpLayerTopDataGeneralGoReact.lossSuffix
    rw [view.2.2.2.2.1]
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h3 := hnow
      omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key (TcpSegmentRfc.netOf netR)
        inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)) := by
    intro q optUrg
    rw [← hc2]
    exact TcpLayerTopDataGeneralGoReact.go_slice_third_duplicate_step config.receive_bytes key
      (TcpSegmentRfc.netOf netR) (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) oldSynAcked hrfin
      timerWf.2.2.2.2.2.2.2.1 hgo
      hseg rfl hverd hack hsyn hfin hak hthird.1 hthird.2.1 hthird.2.2 htime (ecnOn c) optUrg
      hnewreno hlimited (hsmssCap q)
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m])
    ((TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c))
    (fun e he => Or.inl (lossSuffix_quiet c c' c.now.val (ecnOn c) e he)) hest1
  have hsplit : inc' = Inc.appendOwn (procInc inc [Entry.received x m])
      ((TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      (TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)) := by
    rw [hl']; simp
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_third (u := none) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin hverd hbytes
      oldSynAcked rfl hak hthird (ecnOn c) hbudget
  have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    have fast := (TcpLayerTopDataGeneralGoSameAckCong.same_ack_third_budget (x := x)
      (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1 timerWf.2.2.2.2.2.2.2.1
        recvRoom recvLe (by omega) (by rw [hx]; exact hseg) (by rw [hx]; exact hrst)
        (by rw [hx]; exact hsyn) (by rw [hx]; exact hack) hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
        (by rw [hx]; exact hfin) (by rw [hx]; exact hverd) hbytes (by rw [hx]; exact hak)
        oldSynAcked hthird).1
    exact same_ack_cubic_sync_loss (x := x) env hmatch0 (Or.inl hest) oldSynAcked
      (by rw [hx]; exact hseg) (by rw [hx]; exact TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
      hgo view.2.2.2.2.2.1 fast
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc', ← hc2]
    subst hx
    exact TcpLayerTopDataGeneralGoReact.same_ack_karn_third (optUrg := none) (reduced := ecnOn c) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin hverd hbytes hak oldSynAcked
      hthird.1 hthird.2.1 hthird.2.2
  have hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have h1 := hest1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc] at h1
    simpa [proj, procInc] using h1
  have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact same_ack_ecn_sync_loss (hsfin := fun at' h => by rw [hRows.est_fin_none at_ c hslot hest] at h; cases h) (u := none) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin hverd hbytes hak oldSynAcked rfl rfl rfl hestL1 hoff (Or.inl ⟨hthird.1, hthird.2.1, hthird.2.2, oldSynAcked⟩)
  have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    rw [hinc']
    subst hx
    exact same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
      timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
      (Or.inl hnoKept) hfin hverd hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl hverd (fun e he => quietReact_react (lossSuffix_quiet c c' _ _ e he))
  have keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := by
    subst hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, retained, -⟩ :=
      same_ack_ecn_row
        (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) samp)
        (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.1
        timerWf.2.2.2.2.2.2.2.1 recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin
        (Or.inl hnoKept) hfin hverd hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
    exact retained
  exact take_general_go_slice_react hrel hR hRows hNB hDue hdec hsg hign hfind hslot hest hnow hquiet
    hfar hroute hgo hrun hcs_nm hmatch0 env harv hingress hdisc hce hrst hsyn hack hrfin hnoKept hfin hverd hurg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hce_back hnet m hlocal hret samp hsamp hfits hfresh _ (lossSuffix_quiet c c' c.now.val (ecnOn c)) (fun e he => ((TcpLayerTopDataGeneralGoReact.lossSuffix_reaction c c' c.now.val (ecnOn c)) e he).2) hstep hx hinc' hl' hb
    keepHold (open_fields hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic) contained

#print axioms take_general_go_same_ack_third


end Host

end TcpLayerTopDataGeneralGoSameAckFields
