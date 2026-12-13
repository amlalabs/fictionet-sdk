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
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Effect.Arrive.Constants

/-! # Row emit: the header clauses of `SendRules`

The RST, SYN-at-ISS and bare-SYN phase clauses of `TcpProtoSpec.SendRules` for the segment a
row emits, from the plan's flag facts (`PlanFlagFacts`) and the row's `RowMatchesInc`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

variable {deviceMtu : Aeneas.Std.U32}


namespace TcpLayerTopEmitSendHeader

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {pl : output.Plan} {seg : Segment}

/-- The emitted segment never carries RST, so the RST clause holds. -/
theorem rst_clause (hno_rst : seg.header.flags.rst = false) :
    seg.header.flags.rst = true →
      seg.header.flags.fin = false ∧ seg.header.flags.urg = false ∧ seg.header.flags.psh = false :=
  fun h => absurd h (by rw [hno_rst]; decide)

/-- A SYN goes out at the ISS the log has fixed (RFC 9293 §3.4.1). -/
theorem syn_iss_clause (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hff : PlanFlagFacts row pl)
    (hiss_le_max : row.send.iss.val ≤ row.send.max.val)
    (hseq : seg.header.seq = UInt32.ofNat pl.seq.val)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1) :
    seg.header.flags.syn = true →
      ∀ i, (sndState inc.agreed inc.proto).iss = some i → seg.header.seq = i := by
  intro hs i hi
  obtain ⟨hpseq, -, -⟩ := hff.syn_at_iss (hsyn.symm.trans hs)
  rcases Nat.lt_or_ge row.send.iss.val row.send.max.val with hlt | hge
  · obtain ⟨hiss, -⟩ := hrm0.snd_sync hft hlt
    rw [hiss] at hi
    cases hi
    rw [hseq, hpseq]
  · have heq : row.send.max.val = row.send.iss.val := by omega
    obtain ⟨hnil, -, -⟩ := hrm0.unsent_syn_no_syns hft heq
    rw [TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil _ _ hnil] at hi
    cases hi

/-- A bare SYN (no ACK) goes out only in SYN-SENT, so the log is at `start` or `synSent`. -/
theorem syn_phase_clause (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hff : PlanFlagFacts row pl)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hack : seg.header.flags.ack = pl.flags.val.testBit 4) :
    seg.header.flags.syn = true → seg.header.flags.ack = false →
      phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent := by
  intro hs ha
  have hbit : pl.flags.val.testBit 1 = true := hsyn.symm.trans hs
  have hflags : pl.flags = match row.state with
      | .SynSent => arrive.SYN
      | _ => arrive.SYN ||| arrive.ACK := hff.syn_flags hbit
  have hack0 : pl.flags.val.testBit 4 = false := hack.symm.trans ha
  rw [hrm0.phase_eq]
  cases hst : row.state with
  | SynSent =>
    simp only [rowPhase, hst]
    split <;> simp
  | _ =>
    exfalso
    simp only [hst] at hflags
    have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
      simp [UScalar.val_or, arrive.SYN_eq, arrive.ACK_eq]
    rw [hflags, bits] at hack0
    revert hack0
    decide

end TcpLayerTopEmitSendHeader
