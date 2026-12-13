import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersOfferRowInputs`): `OfferRowInputs` obligations

Proves `TcpLayerTopTimersOfferRow.OfferRowInputs` obligations from `TcpTopRel` /
`RowsInv` / `NotBeforeInv` / `DueInv`:

   * `offerRow_rto_of_not_owes`: closes `OfferRowInputs.rto` when `row.owes = false`
     and `HasFourTuple row.state` via `DueInv.unacked_rto_armed` +
     `TcpLayerTopTimersTickRow.earliestOutstanding_of_row`.
   * `offerRow_seatClean_acked_zero` and `offerRow_seatClean_urgent_active_of_pos`:
     proves `ackedStreamOffset inc.agreed inc.proto = 0` whenever `HasFourTuple`
     and `row.send.max = row.send.iss`, deriving `row.send_cold.urgent_active = true`
     from `0 < off`.
   * `send_buf_len_le_u64_sub_limit`: the send buffer bound of `OfferRowInputs.seatClean`
     from `RingWf`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow effNow_val)
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt deviceMtu slotInv_of_invs)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersOfferRowInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Bridges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem s_clock_le_effNow {s : Tcp M Bf Rn Rw Ow} (now : U64) :
    s.clock.val ≤ (effNow s now).val := by
  rw [effNow_val]
  exact Nat.le_max_right _ _

/-- Discharge `OfferRowInputs.rto` from `DueInv.unacked_rto_armed` whenever
`row.owes = false` and `HasFourTuple row.state`. -/
theorem offerRow_rto_of_not_owes
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (notOwes : row.owes = false) :
    row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ (effNow s now).val + max 1000 row.rtt.rto.val := by
  intro off unaLtMax
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot
  have bounds := inv.slot_wf.connected
  obtain ⟨_, hIssUna, _, _, _, hDiff, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, inc, latest, matched, _⟩ := bounds four
  have notClosed : row.state ≠ .Closed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have active : ActiveRowInc deviceMtu mem laws s cs l i row inc := ⟨slot, notClosed, latest, matched⟩
  have heo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
    rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four hIssUna
      (Nat.le_of_lt unaLtMax) (span_of_room hDiff), ite_eq_left unaLtMax]
  obtain ⟨_, rtoBound⟩ := due.unacked_rto_armed i row inc _ active heo
  rcases rtoBound with readyOrDef | finite | sat
  · rcases readyOrDef with owes | deferred
    · rw [notOwes] at owes; cases owes
    · exact Or.inl deferred
  · exact Or.inr (Or.inl finite)
  · have clkLe := s_clock_le_effNow now (s := s)
    exact Or.inr (Or.inr (Nat.le_trans (sat.unheld off) (Nat.add_le_add_right clkLe _)))

private theorem ourSyns_append (p q : List Event) :
    ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
  simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append]

private theorem ourSyns_withPrefixAux_nil (acc l : List Event)
    (hacc : ourSyns acc = []) (hl : ourSyns l = []) :
    ∀ pe ∈ withPrefixAux acc l, ourSyns pe.1 = [] := by
  induction l generalizing acc with
  | nil =>
    intro pe hpe
    simp [withPrefixAux] at hpe
  | cons x xs ih =>
    intro pe hpe
    simp only [withPrefixAux, List.mem_cons] at hpe
    have hsplit : ourSyns ([x] ++ xs) = [] := hl
    rw [ourSyns_append, List.append_eq_nil_iff] at hsplit
    rcases hpe with rfl | hrest
    · exact hacc
    · exact ih (acc ++ [x]) (by rw [ourSyns_append, hacc, hsplit.1]; rfl) hsplit.2 pe hrest

/-- With no sent SYN in the protocol history (`ourSyns p = []`), no octets have
been acknowledged (`ackedStreamOffset a p = 0`). -/
theorem ackedStreamOffset_eq_zero_of_ourSyns_nil (a : Agreed) (p : List Event)
    (hnil : ourSyns p = []) : ackedStreamOffset a p = 0 := by
  have hfold : ∀ (xs : List (List Event × Event)) (acc : Nat),
      acc = 0 → (∀ pe ∈ xs, (sndState a pe.1).iss = none) →
      xs.foldl (fun acc pe =>
        let before := sndState a pe.1
        let after := sndStep a before pe
        if before.iss.isSome && lt32 before.una after.una then
          let delta := (after.una - before.una).toNat
          let synBytes := if !before.synAcked && after.synAcked then 1 else 0
          acc + (delta - synBytes)
        else acc) acc = 0 := by
    intro xs
    induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons pe rest ih =>
      intro acc hacc hall
      simp only [List.foldl_cons]
      have hiss : (sndState a pe.1).iss = none := hall pe List.mem_cons_self
      rw [hiss]
      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih acc hacc (fun q hq => hall q (List.mem_cons_of_mem pe hq))
  unfold ackedStreamOffset
  apply hfold (withPrefix p) 0 rfl
  intro pe hpe
  exact TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a pe.1
    (ourSyns_withPrefixAux_nil [] p rfl hnil pe hpe)

/-- Before the initial SYN / SYN-ACK has been sent (`row.send.max = row.send.iss`),
the acknowledged stream offset is unconditionally `0`. -/
theorem offerRow_seatClean_acked_zero {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {l : List (CallsEv Msg)}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state)
    (hMaxIss : row.send.max = row.send.iss) :
    ackedStreamOffset inc.agreed inc.proto = 0 :=
  ackedStreamOffset_eq_zero_of_ourSyns_nil inc.agreed inc.proto
    (matched.unsent_syn_no_syns four (congrArg UScalar.val hMaxIss)).1

/-- Whenever `ourSyns inc.proto = []` (true for every active matching incarnation
before our initial SYN is sent, by `offerRow_seatClean_acked_zero`) and a
positive urgent end offset is present, `row.send_cold.urgent_active = true`. -/
theorem offerRow_seatClean_urgent_active_of_pos {inc : Inc Msg} {row : conn.Conn Bf Rn} {off : Nat}
    (hNoSyns : ourSyns inc.proto = [])
    (hPos : 0 < off)
    (hActive : row.send_cold.urgent_active = true ↔ ackedStreamOffset inc.agreed inc.proto < off) :
    row.send_cold.urgent_active = true := by
  apply hActive.mpr
  rw [ackedStreamOffset_eq_zero_of_ourSyns_nil inc.agreed inc.proto hNoSyns]
  exact hPos

/-- The send buffer leaves room for `seq.LIMIT` below `U64.max`. -/
theorem send_buf_len_le_u64_sub_limit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM} {row : conn.Conn Bf Rn}
    (hRing : RingWf lwB row.send_buffer) :
    row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val := by
  have hle : row.send_buffer.len.val ≤ Usize.max / 2 := Nat.le_trans hRing.2.1 hRing.1
  have husize : Usize.max ≤ U64.max := by
    rw [Usize.max_def, U64.max_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, U64.numBits, h]
  have hu64 : U64.max = 2 ^ 64 - 1 := by
    rw [U64.max_def]; simp [U64.numBits, UScalarTy.numBits]
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  omega

end Bridges

#print axioms offerRow_rto_of_not_owes
#print axioms send_buf_len_le_u64_sub_limit
#print axioms ackedStreamOffset_eq_zero_of_ourSyns_nil
#print axioms offerRow_seatClean_acked_zero
#print axioms offerRow_seatClean_urgent_active_of_pos

end TcpLayerTopTimersOfferRowInputs
