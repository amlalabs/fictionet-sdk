import TcpProtoSpec.Handshake
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries thresholds_of_row)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoCond

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A TIME-WAIT row has nothing outstanding: its FIN is acknowledged
(`RowMatchesInc.state_sync`), so with no text left (`hbuf0`) SND.MAX is SND.UNA. -/
theorem ne_timeWait_of_outstanding (hrm : RowMatchesInc lwB lwE l nm r inc)
    (hft : HasFourTuple r.state)
    (hiss : r.send.iss.val ≤ r.send.una.val) (hlt : r.send.una.val < r.send.max.val)
    (hbuf0 : r.state = .TimeWait → r.send_buffer.len = 0#usize)
    (hsynst : r.send.una = r.send.iss →
      r.state = .SynSent ∨ r.state = .SynReceived ∨ r.state = .FinWait1)
    (hmaxbuf : r.send.max.val ≤ textStart r + r.send_buffer.len.val +
      (match r.send.fin with | .Sent at' => if r.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinwf : ∀ at' : U64, r.send.fin = conn.Fin.Sent at' →
      (r.send.una.val ≤ at'.val → at'.val = textStart r + r.send_buffer.len.val) ∧
      (at'.val < r.send.una.val → r.send_buffer.len.val = 0)) :
    r.state ≠ .TimeWait := by
  intro htw
  have hlen : r.send_buffer.len.val = 0 := by rw [hbuf0 htw]; rfl
  have hne : r.send.una ≠ r.send.iss := by
    intro he
    rcases hsynst he with h | h | h <;> rw [htw] at h <;> cases h
  have hlt_iss : r.send.iss.val < r.send.una.val := by
    have : r.send.una.val ≠ r.send.iss.val := fun h => hne (UScalar.eq_of_val_eq h)
    omega
  have hts : textStart r = r.send.una.val := by unfold textStart; omega
  rw [hts, hlen] at hmaxbuf
  have hfa : ourFinAcked inc.agreed inc.proto = true := by
    have := (hrm.state_sync hft).2.2.2; rw [htw] at this; exact this
  cases hf : r.send.fin with
  | None => rw [hf] at hmaxbuf; simp at hmaxbuf; omega
  | Queued => rw [hf] at hmaxbuf; simp at hmaxbuf; omega
  | Sent at' =>
    rw [hf] at hmaxbuf
    obtain ⟨hw1, _⟩ := hfinwf at' hf
    by_cases hle : r.send.una.val ≤ at'.val
    · have hat : at'.val = r.send.una.val := by have := hw1 hle; omega
      have hfs := (hrm.fin_sent_iff hft).1 at' hf
      have hsu := (hrm.snd_sync hft (by omega)).2.1
      unfold ourFinAcked at hfa
      rw [hfs, hsu, hat] at hfa
      simp [TcpProtoSpec.Handshake.lt32_iff] at hfa
    · simp only [hle, ↓reduceIte] at hmaxbuf
      omega

end

/-- A nonclosing tick with a SYN physically outstanding keeps its selected
ordinary clock and records the exact counted expiry through all reactions. -/
theorem syn_retry_readback_tick_backoff {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {clk : U64} {ro ao : Bool} {i : Usize} {row after : conn.Conn B E}
    (slot : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey cs l clk ro ao i row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (branch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff row clk)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok after)
    (syn : row.send.una = row.send.iss)
    (finite : after.timers.retransmit ≠ seq.FAR)
    (position : earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val))
    (clockBound : row.retrans.retry_since.val ≤ clk.val)
    (clock : ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)) U8.max) :
    let history := entries inc.log ++ rtoEntries inc row after.congestion clk
    let y := UInt32.ofNat after.send.una.val
    earliestRtoPosition inc.agreed history = some y ∧
      ordinaryRtoStallSince inc.agreed history y = some after.retrans.retry_since.val ∧
      after.retrans.retransmissions.val = min (retransmissionTimeouts inc.agreed history y) U8.max := by
  obtain ⟨_, backoffRun⟩ := TcpLayerTopTimersTickRtoShape.tick_rto_shape _ _ _ _ slot rfl branch run
  have four := backoffRun.four_tuple
  have deadline := backoffRun.effects.retry_deadline
  have unaSince := backoffRun.effects.stall_origins
  have native := backoffRun.effects.host
  have unchanged := backoffRun.effects.preserved
  have outstanding := branch.outstanding
  have issUna := ((slot.slot_wf.connected four)).iss_le_una
  have unacknowledged := (synAcked_false_iff matched four issUna outstanding).mpr syn
  have finiteClock : row.retrans.retry_since.val < seq.FAR.val := by
    have armed : after.timers.retransmit.val < seq.FAR.val :=
      Nat.lt_of_le_of_ne (by rw [deadline]; exact Nat.min_le_right _ _) (fun eq =>
        finite (UScalar.eq_of_val_eq eq))
    rw [deadline] at armed
    omega
  have sameUna : after.send.una = row.send.una := unchanged .sendUna (by decide)
  exact TcpLayerTopTimersRtoRfc.syn_retry_history_after_backoff row after inc.agreed (entries inc.log)
    clk.val (rtoCong inc row after.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto)
    (rtoR1Hit row clk) (rtoR1Report row clk) syn unacknowledged finiteClock position clock count
    sameUna unaSince.2 native.counted_expiry

#print axioms ne_timeWait_of_outstanding
end TcpLayerTopTimersTickRtoCond
