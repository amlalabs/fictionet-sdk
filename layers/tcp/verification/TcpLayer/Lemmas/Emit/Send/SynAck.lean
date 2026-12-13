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
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Effect.Arrive.Constants

/-! # Row emit: the `<SYN,ACK>` clause of `TcpProtoSpec.SendRules`

For the segment a row emits, `f.syn = true → f.ack = true → (peerSyn p).isSome = true ∧
(sndState a p).synAcked = false ∧ RcvNxtOk a p s.header.ack`, with `a = inc.agreed`,
`p = inc.proto`, `s = seg` (the `Tx` built by the assembly has `tx.seg = seg` by definition). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

variable {deviceMtu : Aeneas.Std.U32}


namespace TcpLayerTopEmitSendSynAck

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {pl : output.Plan} {seg : Segment}

/-- A log in SYN-RECEIVED or synchronized has the peer's SYN processed. -/
theorem peerSyn_isSome_of_phase_ge {a : Agreed} {p : List Event}
    (h : phase a p = .synReceived ∨ phase a p = .synchronized) :
    (peerSyn p).isSome = true := by
  cases hps : (peerSyn p).isSome
  · exfalso
    rcases h with h | h <;> simp [phase, established, hps] at h <;> split at h <;> cases h
  · rfl

/-- Outside SYN-SENT and with a four-tuple, the row's phase is SYN-RECEIVED or synchronized. -/
theorem rowPhase_ge_of_live {Bf' Rn' : Type} (c : conn.Conn Bf' Rn')
    (hft : HasFourTuple c.state) (hne : c.state ≠ .SynSent) :
    rowPhase c = .synReceived ∨ rowPhase c = .synchronized := by
  unfold rowPhase
  cases h : c.state <;> simp_all [HasFourTuple]

/-- **The `<SYN,ACK>` clause of `SendRules` for the segment a row emits.**

Premises, with the assembly `rowEmitStepResidual_of_minimal` (TcpLayerTopTimersRowEmitResidualAssembly)
they come from:
* `hrm0 : RowMatchesInc lwB lwE l nm row inc`: the theorem's `hrm0`.
* `hft : HasFourTuple row.state`: the `have hft : HasFourTuple row.state := ready.live`.
* `hff : PlanFlagFacts row pl`: the `have hff : PlanFlagFacts row s'.built.plan := hplanF.1`.
* `hsyn : seg.header.flags.syn = pl.flags.val.testBit 1`: the theorem's `hsyn`, with `pl := s'.built.plan`.
* `hackIff : seg.header.flags.ack = true ↔ (pl.flags &&& arrive.ACK) ≠ 0#u8`: the theorem's `hack_iff`.
* `hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val`:
  the theorem's `hack`.
* `hissUna : row.send.iss.val ≤ row.send.una.val`: `ready.iss_una` (`PreparedRowReady`).
* `hunaNext : row.send.una.val ≤ row.send.next.val`: the third conjunct of `ConnectedRowWf`, which
  is `RowSlotWf.connected (hRows.slot_wf at_ row hslot) hft`.
* `hnextMax : row.send.next.val ≤ row.send.max.val`: `ready.next_max`. -/
theorem syn_ack_clause
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hff : PlanFlagFacts row pl)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hackIff : seg.header.flags.ack = true ↔ (pl.flags &&& arrive.ACK) ≠ 0#u8)
    (hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hissUna : row.send.iss.val ≤ row.send.una.val)
    (hunaNext : row.send.una.val ≤ row.send.next.val)
    (hnextMax : row.send.next.val ≤ row.send.max.val) :
    seg.header.flags.syn = true → seg.header.flags.ack = true →
      (peerSyn inc.proto).isSome = true ∧ (sndState inc.agreed inc.proto).synAcked = false ∧
        RcvNxtOk inc.agreed inc.proto seg.header.ack := by
  intro hs ha
  have hbit : pl.flags.val.testBit 1 = true := hsyn.symm.trans hs
  have hne : row.state ≠ .SynSent := by
    intro hst
    have hst' : row.incarnation.state = .SynSent := hst
    have hflags := hff.syn_flags hbit
    simp only [hst'] at hflags
    have hk := hackIff.mp ha
    rw [hflags] at hk
    exact hk (by rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide)
  have hpeer : (peerSyn inc.proto).isSome = true :=
    peerSyn_isSome_of_phase_ge (by rw [hrm0.phase_eq]; exact rowPhase_ge_of_live row hft hne)
  have hnsn : row.send.iss.val = row.send.next.val := by
    rcases hff.syn_only_at_unacked hbit with hst | hn
    · exact absurd hst hne
    · exact (congrArg UScalar.val hn).symm
  have hsa : (sndState inc.agreed inc.proto).synAcked = false := by
    rcases Nat.lt_or_ge row.send.iss.val row.send.max.val with hlt | hge
    · obtain ⟨-, -, -, hsa, -⟩ := hrm0.snd_sync hft hlt
      rw [hsa]
      exact decide_eq_false (by omega)
    · have hmi : row.send.max.val = row.send.iss.val := by omega
      exact TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil _ _
        (hrm0.unsent_syn_no_syns hft hmi).1
  have hrcv : RcvNxtOk inc.agreed inc.proto seg.header.ack := by
    obtain ⟨rs, hrs, hnext, -⟩ := hrm0.rcv_sync hft hne
    unfold RcvNxtOk
    rw [hrs]
    show seg.header.ack = rs.next
    rw [hack ha, hnext]
  exact ⟨hpeer, hsa, hrcv⟩

end TcpLayerTopEmitSendSynAck
