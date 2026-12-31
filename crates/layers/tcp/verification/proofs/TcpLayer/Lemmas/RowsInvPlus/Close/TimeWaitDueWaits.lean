import TcpLayer.Lemmas.RowsInvPlus.Close.ArriveResetRecordsStep
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveOpenTickClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopRowsInvPlus
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- A due TIME-WAIT row closes before the arrival looks up its recipient again. -/
theorem arrive_time_wait_due_waits
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : isTimeWaitDue row (TcpLayerStepClock.effNow s now) = true)
    (unicast : DestinationUnicast b)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) b := by assumption) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b := by
  have state := ((isTimeWaitDue_eq_true_iff row (TcpLayerStepClock.effNow s now)).mp deadline).1
  obtain ⟨net, bytes, sy, ce, rows, startRel, same, observed, startTarget, publicRun⟩ :=
    TcpLayerTopCloseArriveDue.time_wait_public_take_general now b H.toRel target state unicast
  obtain ⟨cs, reads, hRows, notBefore, due⟩ := H.witness
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have free := free.of_same_rows (t := start) same
  have eqStart : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem start s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl, rfl, rfl, rfl, rfl⟩
  have startSlot : SlotSome mem start i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := observed
    exact slot
  obtain ⟨after, current, events, step, tick, frame, currentSlot, closed, kept, recStep, atTime, onTime⟩ :=
    time_wait_arrival_tick_records now startRel reads
      (TcpLayerTopHandshakeSynSentDue.rowsInv_of_rowsEquiv eqStart hRows.1)
      (TcpLayerTopHandshakeSynSentDue.notBeforeInv_of_rowsEquiv eqStart notBefore)
      (TcpLayerTopHandshakeSynSentDue.dueInv_of_rowsEquiv eqStart due)
      startSlot deadline
  have priorSlot {j old} (other : j ≠ i) (present : SlotSome mem s j old) :
      SlotSome mem after j old := by
    have clockRows : (TcpLayerStepClock.stepped start now).rows = start.rows := by
      unfold TcpLayerStepClock.stepped
      split <;> rfl
    obtain ⟨n, count, inside, read⟩ := present
    apply (frame.slotSome_iff_of_ne other).mpr
    exact ⟨n, by rw [clockRows]; exact same.1.trans count, inside,
      by rw [clockRows]; exact (same.2 j).trans read⟩
  have receipt := TcpLayerTopRowsInvPlusArriveOpenData.finish_open_after_closing_tick_plus
    (start := start) (v6ev := v6ev) H.toRel prepare
    (fun _ _ _ _ matched => matched.settings_reads.1)
    (by rw [state]; trivial) unicast ⟨rfl, rfl⟩ startRel
    (TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv) observed startTarget
    (fun r final run => ⟨final, publicRun r final run, ⟨by cases final; rfl, rfl, fun _ => rfl⟩⟩)
    step tick frame currentSlot closed
    (TcpTopInvPlus.of_step kept recStep (recordsInv_of_rows hRows.2 same.1 same.2)) atTime onTime
    (by
      intro proto dg src dst decoded seg input addr _ _ decode segment _ noReset
      obtain ⟨p, d, src', dst', decoded', wire, addresses, network, data, dec, _, _, found, slot, _⟩ := observed
      have transport := input.symm.trans wire
      injection transport with upwardEq
      injection upwardEq with protoEq dgEq
      subst p; subst d
      rw [addr] at addresses
      obtain ⟨sameSrc, sameDst⟩ := Prod.mk.inj (Library.ok_inj addresses)
      subst src'; subst dst'
      rw [decode] at dec
      injection (Library.ok_inj dec) with decodedEq
      subst decoded'
      exact TcpLayerTopCloseArriveTwLeaves.due_control (proto := proto)
        startRel state addr network data decode segment found slot noReset)
  exact TcpLayerTopArriveOver.ArriveOblOver.mono
    (fun _ _ _ r => ⟨r.1, r.2.after_closed_tick currentSlot closed (fun _ _ => priorSlot)⟩) receipt

/-- A TIME-WAIT arrival accounts for waits through either expiry or a live take. -/
theorem arrive_time_wait_with_waits
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (target : TargetsRow mem s b i row hasFin) (state : row.state = .TimeWait)
    (unicast : DestinationUnicast b)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) b := by assumption) :
    ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b := by
  by_cases due : TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now
  · exact arrive_time_wait_due_waits now b H target due unicast prepare v6ev
  · exact arrive_time_wait_live_waits now b H target state unicast due v6ev

end TcpLayerTopRowsInvPlusClose
