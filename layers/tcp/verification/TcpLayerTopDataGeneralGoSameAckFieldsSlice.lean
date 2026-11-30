import TcpLayerTopDataGeneralGoSameAckReact
import TcpLayerTopHandshakeTickTrace
import TcpLayerTopDataGeneralGoSameAckFieldsRow
import TcpLayerTopDataGeneralGoSameAckFieldsSpec
import TcpLayerTopDataGeneralGoRtoArmed

/-! # TcpLayerTopDataGeneralGoSameAckFields: ecn_sync on the same-ACK slice (slice, quiet and loss) -/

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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg.header.flags.fin)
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
      exact hnc ⟨hb, fun g => g.elim (fun e => by omega) hng⟩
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
    have hc : eceCut c sg := ⟨hb, fun g => g.elim (fun e => by omega) hng⟩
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg.header.flags.fin) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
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
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, -, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have est2 : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state lwB lwE env hest hgo posLift).trans
      (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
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
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hclose : c.state = .Closing → c2.state ≠ .TimeWait)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val → ¬ SameAckFirst c sg)
    (hrec : c2.congestion.recovery = c.congestion.recovery)
    (hcwL : c.congestion.cwnd.val ≤ 1073725440)
    (hnc : ¬ eceCut c sg)
    (hlt : c2.congestion.cwnd.val < c.congestion.cwnd.val) :
    (inRecovery inc.agreed (entries inc.log) = true ∨
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
    sackAgreed inc.proto = true := by
  have hft : HasFourTuple c.state := by
    rcases hopen with e | e | e | e | e | e <;> rw [e] <;> trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨position, lifted, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, -, e1cong, e1una, e1max, e1fin, -, -, ⟨-, e1iss⟩,
      hecev, hcall, hskip, -, s2una, -, s2has, s2last, -, hdup0, hnodup0, hk30, -, -⟩ :=
    same_ack_ecn_walk lwE env.sacked hlim env.cong hopen hgo lifted unadvanced
  -- no cut: `handle_ece` leaves the old congestion state
  have hs2 : s2.congestion = c.congestion :=
    same_ack_handle_ece_cong e1ecn e1cong e1una e1max e1fin e1iss hecev hcall hskip hnc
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
    rcases hk30 with (⟨-, h⟩ | hent) | ⟨hcl, h2tw⟩
    · exact h
    · exfalso
      have e1 := hent.2.2.2.1
      have e2 := hent.2.2.2.2
      rw [hrec] at e2
      rw [hstage.1, e2] at e1
      cases e1
    · exact absurd h2tw (hclose hcl)
  rw [hc2] at hlt
  obtain ⟨hiu, hfast, hsack⟩ := hstage.2 hlt
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  exact ⟨(hm.cong_sync hft hestL).2.2.2.2.2.1.mp hfast,
    hm.sack_agreed_of_repair hft
      (by rcases hopen with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h)
      (by rcases hopen with e | e | e | e | e | e <;> rw [e] <;> intro h <;> cases h)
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg.header.flags.fin)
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
      same_ack_quiet_drop_sack lwB lwE env hm hseg hgo
        (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest)
        (fun h => absurd h (TcpLayerTopDataGeneralGoTakesText.TakesText.ne_closing hest)) hnoadv hquiet hrec hcwL
        (of_decide_eq_false hd) (by rw [vcong] at hlt; exact hlt)) hp)
  by_cases hc : eceCut c sg
  · right
    have hne : ¬ (c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧
        c'.ecn.reduced_until = c.ecn.reduced_until) := by
      rintro ⟨-, -, hru⟩
      apply hc.2
      exact Or.inr (Or.inr (hru ▸ (r3 hc).2.1))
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg.header.flags.fin) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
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
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have est2 : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state lwB lwE env hest hgo posLift).trans
      (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  exact same_ack_ecn_sync_quiet_tail (hsyn' := by rw [vstate, est2]; exact TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest) (hsfin := hsfin) (u := u) lwB lwE env hm hseg hsyn hgo hest hkf1 hfin hnoadv vsend tagr
    tecn sameTimer est2 hiu hact hceh hxt hestL1 hoff hquiet hmay hrec vcong hcwL

#print axioms same_ack_ecn_sync_quiet

/-- `ecn_sync` on the same-ACK slice when the arrival starts fast retransmit or
a SACK entry into fast recovery (RFC 6675 section 5; `hloss`: the third duplicate
ACK, or no third duplicate and the recovery state changed), for the record's new log
with `lossSuffix` after the receive, whose `cwndReduced` is recorded exactly when ECN
is on; for any receive tail that keeps the send state, the agreement and the retransmission timer
of the row `c2` the ACK check left and takes the tail's ECN steps. -/
theorem same_ack_ecn_sync_loss_tail (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg.header.flags.fin)
    (vsend : c'.send = c2.send) (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit)
    (est2 : c2.state = c.state) (hsyn' : c'.state ≠ .SynSent)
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
  refine same_ack_ecn_sync_slice_tail (hsyn' := hsyn') (hsfin := hsfin) lwB lwE env hm hseg hsyn hgo
    hest hkf1 hfin (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) vsend tagr tecn sameTimer est2 hiu
    hact hceh hxt hestL1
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

#print axioms same_ack_ecn_sync_loss_tail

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
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg.header.flags.fin) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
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
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, -, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    go_slice_ecn_tail lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg
      (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  have est2 : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state lwB lwE env hest hgo posLift).trans
      (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  exact same_ack_ecn_sync_loss_tail (hsyn' := by rw [vstate, est2]; exact TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest) (hsfin := hsfin) (u := u) lwB lwE env hm hseg hsyn hgo hest hkf1 hfin vsend tagr
    tecn sameTimer est2 hak hiu hact hceh hxt hestL1 hoff hloss

#print axioms same_ack_ecn_sync_loss

end Slice

end TcpLayerTopDataGeneralGoSameAckFields
