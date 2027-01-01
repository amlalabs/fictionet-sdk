import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Send.PlanNoHigh
import TcpLayer.Lemmas.Emit.Send.SynAck
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RetransSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.DeviceMms

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopEmitSendPlanNoHigh (high_bits)
open TcpLayerTopTimersRowEmit (rowNet)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendHOptionsEcnFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Row emit: the option and ECN clauses of `SendOk` for the emitted segment

The MSS, window-scale, SACK-permitted, ECN-setup `<SYN,ACK>`, ECT, CWR and ECE clauses of
`TcpProtoSpec.SendRules` for the segment a row emits, each proved from the emit context
`EmitSendCtx`. The wire facts come from `write_wire_facts`, which needs the plan's URG, ECE and
CWR bits clear: `plan_noHigh` walks `output.Conn.plan` (every planner sets only FIN, SYN, PSH
and ACK) and `plan_flags_noHigh` carries it to the prepared plan. -/

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

section Ctx

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

/-! ## Facts about the emitted segment -/

/-- A plan with text runs after the acknowledged SYN: with SND.UNA = ISS the row is in
SYN-SENT or SYN-RECEIVED (no text planned) or a FIN-WAIT-1 / CLOSING row with an empty send
buffer. -/
theorem iss_lt_una (pos : 0 < s'.built.plan.text.val) : row.send.iss.val < row.send.una.val := by
  by_contra late
  have before := C.ready.iss_una
  have same : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
  obtain ⟨_, inBuf, _⟩ := C.hspan pos
  rcases (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2 same with h | h | h | h
  · rw [(C.hff.synSent_only h).1] at pos; exact absurd pos (by decide)
  · rw [C.hff.synRecv_no_text h] at pos; exact absurd pos (by decide)
  · have empty := C.hrm0.syn_unacked_no_text C.hft same h
    rw [empty] at inBuf
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z] at inBuf
    omega
  · have empty := C.hreads.closing_no_text h same
    rw [empty] at inBuf
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z] at inBuf
    omega

theorem flight : row.send.max.val - row.send.una.val ≤ 1073741826 := by
  have fl := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).send_room
  omega

theorem una_le_next : row.send.una.val ≤ row.send.next.val := by
  have h := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
  exact h

theorem shift_le : row.agreed.receive_shift.val ≤ 14 := by
  have h := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).receive_shift_le
  exact h

theorem text_le : s'.built.plan.text.val ≤ 65535 := by
  obtain ⟨_, htot_le, hmax, _, _⟩ :=
    TcpLayerTopTimersBurstHost.build_header_and_len _ _ _ _ row s'.built.plan s'.built
      C.ready.cold_tx_sound C.ready.tx_ok C.ready.built_ok
  by_cases h0 : s'.built.plan.text.val = 0
  · omega
  · have hp := Nat.pos_of_ne_zero h0
    have htv : (UScalar.cast .Usize s'.built.plan.text).val = s'.built.plan.text.val := by
      rw [UScalar.cast_val_eq]
      have h1 := (C.hspan hp).1; have h2 := (C.hspan hp).2.1
      have h3 : row.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := row.send_buffer.len.hBounds
      exact Nat.mod_eq_of_lt (by omega)
    rw [htv] at htot_le; omega

theorem nonempty (pos : 0 < s'.built.plan.text.val) : seg.data ≠ [] := by
  intro e
  have := C.hdlen
  rw [e, List.length_nil] at this
  omega

/-- A segment with text is a probe exactly when the send window is zero. -/
theorem probe_iff (pos : 0 < s'.built.plan.text.val) :
    isProbe inc.agreed inc.proto seg = true ↔ row.send.window.val = 0 := by
  have hu := iss_lt_una C pos
  exact TcpLayerTopTimersRowEmitActive.isProbe_iff_zero_window_of_synAcked C.hft C.hrm0
    (Nat.lt_of_lt_of_le hu C.ready.una_max) hu (C.ready.occupied_not_time_wait (Or.inl pos))
    seg (nonempty C pos)

theorem textStart_le (pos : 0 < s'.built.plan.text.val) : textStart row ≤ s'.built.plan.seq.val := by
  have hu := iss_lt_una C pos
  have hs := (C.hspan pos).1
  unfold textStart
  change max row.send.una.val (row.send.iss.val + 1) ≤ _
  change row.send.una.val ≤ _ at hs
  omega

theorem syn_no_text : seg.header.flags.syn = true → s'.built.plan.text = 0#u64 :=
  fun h => (C.hff.syn_at_iss (C.hsyn.symm.trans h)).2.1

/-- The octets of the emitted segment not sent before are those at or past SND.MAX. -/
theorem newCount :
    newOctets inc.agreed inc.proto seg =
      s'.built.plan.seq.val + s'.built.plan.text.val - max row.send.max.val s'.built.plan.seq.val := by
  have fl := flight C
  have tl := text_le C
  have sl := C.ready.plan_facts.seq_le_max
  change s'.built.plan.seq.val ≤ row.send.max.val at sl
  apply TcpLayerTopTimersRowEmitActive.newOctets_of_sentBefore (tx := emitTx s' row inc hd out' seg) C.hft C.hrm0 C.hno_rst C.hseq C.hdlen
    (syn_no_text C) (textStart_le C) (fun _ => sl)
  · intro pos
    have hb := (C.hspan pos).2.1
    have ht := textStart_le C pos
    have hu := iss_lt_una C pos
    unfold textStart
    change s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.send.una.val + row.send_buffer.len.val at hb
    omega
  · intro _
    omega
  · omega

end Ctx

section Clauses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

/-! ## The clauses -/

/-- RFC 9293 section 3.7.1: MSS only on a SYN, within the local MMS_R. -/
theorem mss_of_ctx :
    ∀ v ∈ (emitTx s' row inc hd out' seg).seg.mssValues,
      (emitTx s' row inc hd out' seg).seg.header.flags.syn = true ∧
        v + 20 ≤ (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).mmsR := by
  dsimp only [emitTx]
  intro v hv
  obtain ⟨hmss, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  rw [hmss] at hv
  cases hs : s'.built.plan.flags.val.testBit 1 with
  | false => rw [hs] at hv; simp at hv
  | true =>
    rw [hs] at hv; simp only [↓reduceIte, List.mem_singleton] at hv; subst hv
    refine ⟨C.hsyn.trans hs, ?_⟩
    have ok : row.agreed.receive_mss.val + 20 ≤ (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).mmsR := by
      rw [C.hrm0.receive_mss_ok C.hft, TcpLayerDeviceMms.deviceMss_add_twenty]
      obtain ⟨_, hrel⟩ := C.hrelE
      have small : deviceMtu.val ≤ 65555 := by
        rcases hrel.clock_inv.device_mtu_range with zero | inside
        · rw [zero]; decide
        · omega
      show tcpDeviceMms _ deviceMtu.val ≤ tcpDeviceMms .v4 deviceMtu.val
      cases TcpLayerDeviceMms.nativeVersion row.ends.network
      · exact Nat.le_refl _
      · exact TcpLayerDeviceMms.v6_le_v4 _ small
    have hm : (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).mmsR ≤ 65515 :=
      TcpLayerDeviceMms.v4_le _
    have hlt : row.agreed.receive_mss.val < 65536 := by omega
    have hcast : (UScalar.cast UScalarTy.U16 row.incarnation.agreed.receive_mss).val =
        row.agreed.receive_mss.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt)
    rw [hcast]
    exact ok

/-- RFC 2018 section 2: SACK-permitted only on a SYN. -/
theorem sackPermitted_of_ctx :
    (emitTx s' row inc hd out' seg).seg.hasSackPermitted = true →
      (emitTx s' row inc hd out' seg).seg.header.flags.syn = true := by
  dsimp only [emitTx]
  intro h
  obtain ⟨_, _, hsp, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  rw [hsp] at h
  exact C.hsyn.trans (Bool.and_eq_true _ _ |>.mp h).1

/-- RFC 3168 section 6.1.1: an ECN-setup `<SYN,ACK>` answers an ECN-setup SYN of the peer. -/
theorem ecnSetup_of_ctx :
    (emitTx s' row inc hd out' seg).seg.isEcnSetupSynAck = true →
      ((peerSyns inc.proto).any fun x => x.isEcnSetupSyn) = true := by
  dsimp only [emitTx]
  intro hesa
  obtain ⟨_, _, _, _, _, hece, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  unfold Segment.isEcnSetupSynAck at hesa
  simp only [Bool.and_eq_true] at hesa
  obtain ⟨⟨hsa, hece_t⟩, _⟩ := hesa
  have hs_t : s'.built.plan.flags.val.testBit 1 = true := by
    unfold Segment.isSynAck at hsa
    have := (Bool.and_eq_true _ _ |>.mp hsa).1
    rwa [C.hsyn] at this
  have ha_t : s'.built.plan.flags.val.testBit 4 = true := by
    unfold Segment.isSynAck at hsa
    have := (Bool.and_eq_true _ _ |>.mp hsa).2
    rwa [C.hack_bit] at this
  rw [hece, hs_t, ha_t] at hece_t
  simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_and] at hece_t
  have hecn_on : row.agreed.ecn = .On := by
    change row.incarnation.agreed.ecn = .On
    cases he : row.incarnation.agreed.ecn with
    | On => rfl
    | Off => rw [he] at hece_t; simp at hece_t
  have hnss : row.incarnation.state ≠ .SynSent := by
    intro h0
    have hfl := C.hff.syn_flags hs_t
    rw [h0] at hfl
    rw [hfl] at ha_t
    revert ha_t; rewrite [arrive.SYN_eq]; decide
  have hnext : row.incarnation.send.next = row.incarnation.send.iss := by
    rcases C.hff.syn_only_at_unacked hs_t with h | h
    · exact absurd h hnss
    · exact h
  have hune := una_le_next C
  have hiu := C.ready.iss_una
  have huna : row.send.una = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have hv := congrArg UScalar.val hnext
    change row.send.next.val = row.send.iss.val at hv
    omega
  exact C.hrm0.ecn_setup_syn_ack C.hft hecn_on huna

/-- RFC 3168 section 6.1.2: no CWR without a reduction owed. -/
theorem cwrOff_of_ctx :
    ectEver inc.proto = true →
      (emitTx s' row inc hd out' seg).seg.header.flags.syn = false →
        cwrPending inc.agreed inc.proto = false →
          (emitTx s' row inc hd out' seg).seg.header.flags.cwr = false := by
  dsimp only [emitTx]
  intro hect_ev hnsyn hncwr
  obtain ⟨_, _, _, _, _, _, hcwr, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  obtain ⟨_, _, _, _, _, hcwr2, _⟩ := C.hrm0.ecn_sync C.hft
  have hcwr_f : row.ecn.cwr_owed = false := by
    by_contra h
    have ht := Bool.eq_true_of_not_eq_false h
    rw [hcwr2 ht hect_ev] at hncwr; cases hncwr
  have hsyn_f : s'.built.plan.flags.val.testBit 1 = false := C.hsyn.symm.trans hnsyn
  have hcwr_f' : row.incarnation.ecn.cwr_owed = false := hcwr_f
  rw [hcwr, hsyn_f, hcwr_f']; simp

/-- Before a SYN of the peer is taken no CE mark is echoed: the row is in SYN-SENT, with ECN
off. So `ecnRequired`, true once our ECN-setup SYN has gone, asks for no ECE there. -/
theorem eceOn_false_of_no_peerSyn (noPeer : peerSyn inc.proto = none) :
    eceOn inc.proto = false := by
  have waiting : row.state = .SynSent := by
    by_contra live
    have peer := TcpLayerTopEmitSendSynAck.peerSyn_isSome_of_phase_ge (a := inc.agreed) (by
      rw [C.hrm0.phase_eq]
      exact TcpLayerTopEmitSendSynAck.rowPhase_ge_of_live row C.hft live)
    rw [noPeer] at peer
    cases peer
  have quiet : row.ecn.ece_owed = false :=
    C.hreads.ecn_off_quiet C.hft (C.hreads.syn_sent waiting).ecn_off
  obtain ⟨_, _, _, owed, _⟩ := C.hrm0.ecn_sync C.hft
  exact Bool.eq_false_iff.mpr fun on => by
    rw [(owed (.inr waiting)).mp on] at quiet
    cases quiet

/-- RFC 3168 section 6.1.3: ECE on an ACK exactly while an echo is owed. -/
theorem ece_of_ctx :
    (emitTx s' row inc hd out' seg).seg.header.flags.syn = false →
      (emitTx s' row inc hd out' seg).seg.header.flags.ack = true →
        (emitTx s' row inc hd out' seg).seg.header.flags.rst = false →
          ((emitTx s' row inc hd out' seg).seg.header.flags.ece = true → eceOn inc.proto = true) ∧
            (ecnRequired inc.proto = true →
              eceOn inc.proto = true → (emitTx s' row inc hd out' seg).seg.header.flags.ece = true) := by
  dsimp only [emitTx]
  intro hnsyn hack _
  obtain ⟨_, _, _, _, _, hece, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  obtain ⟨_, _, enables, hece0, _, _, _⟩ := C.hrm0.ecn_sync C.hft
  have hsyn_f : s'.built.plan.flags.val.testBit 1 = false := C.hsyn.symm.trans hnsyn
  have hack_t : s'.built.plan.flags.val.testBit 4 = true := C.hack_bit.symm.trans hack
  rw [hece, hsyn_f, hack_t]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  have enabledOfOwed : row.incarnation.ecn.ece_owed = true → row.agreed.ecn = .On := fun owed => by
    cases agreed : row.agreed.ecn with
    | Off => exact absurd ((C.hreads.ecn_off_quiet C.hft agreed).symm.trans owed) Bool.false_ne_true
    | On => rfl
  refine ⟨fun h => ?_, fun required hece_on => ?_⟩
  · have owed := (Bool.and_eq_true _ _ |>.mp h).2
    exact (hece0 (.inl (enabledOfOwed owed))).mpr owed
  have owed : row.incarnation.ecn.ece_owed = true := by
    cases peer : peerSyn inc.proto with
    | none => rw [eceOn_false_of_no_peerSyn C peer] at hece_on; cases hece_on
    | some _ => exact (hece0 (.inl (enables required (by rw [peer]; rfl)))).mp hece_on
  have enabled := enabledOfOwed owed
  have enabled' : row.incarnation.agreed.ecn = .On := enabled
  have owed' : row.incarnation.ecn.ece_owed = true := owed
  simp [enabled', owed', TcpLayerTopTimersRowEmitActive.ecnIsOn]

end Clauses
end TcpLayerTopEmitSendHOptionsEcnFill
