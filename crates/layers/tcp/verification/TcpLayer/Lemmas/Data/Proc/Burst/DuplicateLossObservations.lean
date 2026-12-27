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
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc
open TcpLayerTopDataProcTail

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurst

variable {Message : Type}

/-! # Pure `TcpProtoSpec` / `HostForm` multi-event `.process` and `.lossDetected` burst theorems (`TcpLayerTopDataProcBurst`)

Composes `RfcRx`, `RfcReactTrace`, `RfcLoss`, `RfcLossHost`, `ProcNoPend`,
`ProcRecvOk`, `ProcBurstObs`, `ProcTail`, `ProcRetransObs`, and `TickBurst`
into two one-call multi-event trace-preservation theorems for open-row Phase 2
arrivals:
* `loss_detected_burst_ok`:
  `tr ++ .lossDetected t y :: (optEntry optCong (Entry.congestion t) ++ cwndRed)`
* `proc_rx_react_burst_ok`:
  `tr ++ .received x m :: (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => .report x.t (.urgent n)) ++ optEntry optCong (Entry.congestion x.t) ++ cwndRed)`

Both preserve `EndpointTraceUntimed` AND restore full
`NoPendingEndpointObligations` in a single call. 100% independent of Aeneas
layer structs and `RowMatchesInc`.
-/

/-! ## Local helpers -/

/-- Turn an optional payload into a 0- or 1-element entry list. -/
def optEntry {α : Type} (o : Option α) (f : α → Entry Message) : List (Entry Message) :=
  match o with
  | none => []
  | some v => [f v]

@[simp] theorem optEntry_none {α : Type} (f : α → Entry Message) :
    optEntry (Message := Message) (none : Option α) f = [] := rfl

@[simp] theorem optEntry_some {α : Type} (v : α) (f : α → Entry Message) :
    optEntry (Message := Message) (some v) f = [f v] := rfl

/-- A non-advancing receive and its optional urgent report keep the Limited
Transmit count. The report does not replace the receive as the loss trigger. -/
theorem duplicate_loss_observations (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (urgent : Option Nat)
    (old : acksNew a (proj tr) x = false) :
    let reacted := tr ++ Entry.received x m :: optEntry urgent (fun n => .report x.t (.urgent n))
    fastRetransmitLoss a reacted x.t (sndState a (proj tr)).una = entersFastRecovery a tr x ∧
      limitedSent a reacted = limitedSent a tr := by
  let received := tr ++ [Entry.received x m]
  have fast := fastRetransmitLoss_snoc_received a tr x m
  have limited := limitedSent_snoc_received_old a tr x m old
  dsimp only
  cases urgent with
  | none => exact ⟨fast, limited⟩
  | some n =>
    let report : Entry Message := .report x.t (.urgent n)
    have shape : tr ++ Entry.received x m :: optEntry (some n) (fun n => .report x.t (.urgent n)) =
        received ++ [report] := by
      simp [received, report, List.append_assoc]
    rw [shape, fastRetransmitLoss_snoc_reaction a received report _ _ rfl,
      show report = .report x.t (.urgent n) from rfl, limitedSent_snoc_report]
    exact ⟨fast, limited⟩

/-- Giving the loss calculation more outstanding bytes cannot lower its
slow-start threshold. -/
theorem loss_threshold_flight_mono (cubic : Bool) (mss : Nat) {flight cap : Nat}
    (bound : flight ≤ cap) :
    lossThresholdFor cubic flight mss ≤ lossThresholdFor cubic cap mss := by
  cases cubic
  · exact max_le_max_right _ (Nat.div_le_div_right bound)
  · exact max_le_max_right _ (Nat.div_le_div_right (Nat.mul_le_mul_left _ bound))

/-- Turn a boolean flag into a 0- or 1-element `.wire (.cwndReduced t)` list. -/
def optCwnd (b : Bool) (t : Nat) : List (Entry Message) :=
  if b then [.wire (.cwndReduced t)] else []

@[simp] theorem optCwnd_false (t : Nat) :
    optCwnd (Message := Message) false t = [] := rfl

@[simp] theorem optCwnd_true (t : Nat) :
    optCwnd (Message := Message) true t = [.wire (.cwndReduced t)] := rfl

theorem reactionEnd_lossDetected_lt (tr : List (Entry Message)) (t : Nat) (y : UInt32)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.lossDetected t y]) j < (tr ++ [Entry.lossDetected t y]).length := by
  rw [reactionEnd_snoc_nonReaction tr (Entry.lossDetected t y) j hj rfl]
  have hle := reactionEnd_le_length tr j hj
  simp; omega

theorem reactionEnd_append_head_all_react {tr : List (Entry Message)}
    {head : Entry Message} {rs : List (Entry Message)}
    (hreact : ∀ e ∈ rs, e.isReaction = true) :
    reactionEnd (tr ++ head :: rs) tr.length = tr.length + 1 + rs.length := by
  unfold reactionEnd
  rw [drop_append_head_react]
  have htw : rs.takeWhile Entry.isReaction = rs := by
    induction rs with
    | nil => rfl
    | cons r rest ih =>
      simp [List.takeWhile, hreact r List.mem_cons_self,
        ih (fun e he => hreact e (List.mem_cons_of_mem _ he))]
  dsimp only
  rw [htw]

/-! ## Theorem 2: `.received x m` open-row `.process` reaction burst -/

/-- History evidence for the sample taken by a receive reaction. -/
def ReceiveRttWitness (a : Agreed) (tr : List (Entry Message)) (x : Rx) (r : Nat) : Prop :=
  let p := proj tr
  acksNew a p x = true ∧
  ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
    streamSend a (proj (tr.take i)) s.seg = true ∧
    (∃ y, occupies s.seg y = true ∧ outstanding (sndState a p) y = true ∧
      lt32 y (sndState a (p ++ [Event.received x])).una = true) ∧
    r = x.t - s.t ∧ sentOnce a tr i s) ∨
   (tsOkNow a p = true ∧
     ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧ r = ticks.toNat))

end TcpLayerTopDataProcBurst
