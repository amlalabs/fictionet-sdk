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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry proto_procInc sndState_cwnd cwndOnly_proj)
open TcpLayerTopFrame (Fld rowMatchesInc_ofFields)
open TcpLayerSackInv (boardOf)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAdvRow

/-- `urgent_sync` of the processed row of an advancing ACK, given the acknowledged stream
offset of the old log (`hold_off`: SND.UNA - ISS - 1, 0 while SND.UNA = ISS, our FIN, if
sent, not acknowledged). The run clears the urgent flag exactly when the ACK reaches SND.UP
(`advance_una_cold`), and the acknowledged stream offset grows by the octets this ACK covers,
less our SYN when this ACK is the first to cover it (`hsa`: our SYN acknowledged before, or
SND.UNA = ISS and the log with the receive appended has it acknowledged); the reaction
entries are no `SEND` calls and only `cwndReduced` protocol events. -/
theorem advancing_ack_urgent_sync_of_offset {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {ack : U64}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state)
    (hold_off : ackedStreamOffset inc.agreed inc.proto = c.send.una.val - (c.send.iss.val + 1))
    (huna_le : c.send.una.val ≤ c.send.max.val)
    (hdiff : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hsa : c.send.iss.val < c.send.una.val ∨
      (c.send.una = c.send.iss ∧
        (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true))
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hnew : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (k_iss : c'.send.iss = c.send.iss)
    (k_urg : c'.send_cold.urgent = c.send_cold.urgent)
    (k_uact : c'.send_cold.urgent_active =
      (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
       else c.send_cold.urgent_active)) :
    Fld.urgent_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hile : c.send.iss.val ≤ c.send.una.val := by
    rcases hsa with h | ⟨h, -⟩
    · omega
    · have := congrArg UScalar.val h; omega
  have hss := hm.snd_sync hft (by omega)
  have hgap : ack.val - c.send.una.val < 2147483648 := by omega
  obtain ⟨hlt32, hdelta⟩ := ofNat32_lt_sub (u := c.send.una.val) (v := ack.val) hadv hgap
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have hcw : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj es) =
      ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) :=
    cwnd_list (fun p => ackedStreamOffset inc.agreed p)
      (fun p t => TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced
        inc.agreed p t) _ _ hws
  have hrx := TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received inc.agreed
    inc.proto x
  -- The octets this ACK covers, less our SYN when it is the first ACK of it.
  have hstep_off : ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) =
      ack.val - c.send.iss.val - 1 := by
    rcases hsa with hsa | ⟨hui, hsa'⟩
    · simp only [hss.1, hss.2.1, hss.2.2.2.1, hnew, Option.isSome_some, hlt32, Bool.and_true,
        ↓reduceIte, hdelta, decide_eq_true hsa, Bool.not_true, Bool.false_and] at hrx
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hrx
      rw [hrx, hold_off]
      omega
    · have hiu : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
      have hnsa : ¬ c.send.iss.val < c.send.una.val := by omega
      simp only [hss.1, hss.2.1, hss.2.2.2.1, hnew, Option.isSome_some, hlt32, Bool.and_true,
        ↓reduceIte, hdelta, decide_eq_false hnsa, hsa', Bool.not_false] at hrx
      rw [hrx, hold_off]
      omega
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hnew_off : ackedStreamOffset (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = ack.val - c.send.iss.val - 1 := by
    rw [hproto]
    change ackedStreamOffset inc.agreed _ = _
    rw [hcw, hstep_off]
  have hurgE : urgentEndOffset (entries (procInc inc (Entry.received x m :: es)).log) =
      urgentEndOffset (entries inc.log) := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    rw [show entries inc.log ++ Entry.received x m :: es = entries inc.log ++ [Entry.received x m] ++ es
      by simp]
    rw [urgentEndOffset_react _ es hes, TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx]
  have hold := hm.urgent_sync hft
  dsimp only [Fld.holds]
  intro _
  rw [hurgE, k_urg, k_uact, hnew_off, k_iss]
  revert hold
  cases urgentEndOffset (entries inc.log) with
  | none =>
    intro hold
    simp only at hold ⊢
    simp [hold]
  | some off =>
    intro hold
    simp only at hold ⊢
    obtain ⟨hu, hiff⟩ := hold
    rw [hold_off] at hiff
    by_cases hge : ack >= c.send_cold.urgent
    · have hgev : c.send_cold.urgent.val ≤ ack.val := hge
      cases hua : c.send_cold.urgent_active
      · rw [hua] at hiff
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_iff, Nat.not_lt] at hiff ⊢
        exact ⟨False.elim, by omega⟩
      · have hu' := hu hua
        simp only [Bool.true_and, hge, decide_true, ↓reduceIte, Bool.false_eq_true, false_iff,
          Nat.not_lt]
        exact ⟨False.elim, by omega⟩
    · have hltv : ack.val < c.send_cold.urgent.val := by
        have : ¬ (c.send_cold.urgent.val ≤ ack.val) := hge
        omega
      cases hua : c.send_cold.urgent_active
      · rw [hua] at hiff
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_iff, Nat.not_lt] at hiff ⊢
        exact ⟨False.elim, by omega⟩
      · have hu' := hu hua
        rw [hua] at hiff
        simp only [Bool.true_and, hge, decide_false, Bool.false_eq_true, ↓reduceIte, true_iff]
          at hiff ⊢
        exact ⟨fun _ => hu', by omega⟩

/-- `urgent_sync` of the processed row of an advancing ACK. The run clears the urgent flag
exactly when the ACK reaches SND.UP (`advance_una_cold`), and the acknowledged stream offset,
SND.UNA - ISS - 1 before (`TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin`), grows by the
octets this ACK covers; the reaction entries are no `SEND` calls and only `cwndReduced`
protocol events. -/
theorem advancing_ack_urgent_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {ack : U64}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened staleOffer handedOff (cookie := inc.own.any Ev.isRebuilt))
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state)
    (hfin : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hiss_le : c.send.iss.val ≤ c.send.una.val)
    (huna_le : c.send.una.val ≤ c.send.max.val)
    (hdiff : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hmax_buf : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      match c.send.fin with
      | conn.Fin.Sent at' => if c.send.una.val ≤ at'.val then 1 else 0
      | _ => 0)
    (hsa : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hnew : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (k_iss : c'.send.iss = c.send.iss)
    (k_urg : c'.send_cold.urgent = c.send_cold.urgent)
    (k_uact : c'.send_cold.urgent_active =
      (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
       else c.send_cold.urgent_active)) :
    Fld.urgent_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hmax_buf' : c.send.max.val ≤ textStart c + c.send_buffer.len.val := by
    rcases hfin with hf | hf <;> rw [hf] at hmax_buf <;> simpa using hmax_buf
  have hold_off := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin lwB lwE
    htr hm.butKarn hft hfin hiss_le huna_le hdiff hmax_buf'
  have hts : textStart c = c.send.una.val := by unfold textStart; omega
  rw [hts] at hold_off
  exact advancing_ack_urgent_sync_of_offset hm hft hold_off huna_le hdiff (Or.inl hsa) hadv hack_le
    hnew
    hes k_iss k_urg k_uact

end TcpLayerTopDataGeneralGoAdvRow
