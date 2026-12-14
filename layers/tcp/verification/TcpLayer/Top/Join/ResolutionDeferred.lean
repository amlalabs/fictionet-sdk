import TcpLayer.Top.Join.ResolutionTrace
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound

/-! Ordinary deferral keeps a prepared row's existing waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstHost TcpLayerTopTimersChosen

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem WaitersAccounted.of_deferred
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow} {waits : Nat → Option Nat}
    {events : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (accounted : WaitersAccounted (mem := mem) prepared waits)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (run : (tcpTakes mem).LayerInst.deferred prepared now = ok after) :
    WaitersAccounted (mem := mem) after waits := by
  change Tcp.deferred_chosen mem prepared now = ok after at run
  obtain ⟨_, _, chosen⟩ := prepare_retry_flight_spec now rel prep
  rcases chosen hd rfl with reset | ⟨i, row, selected, present, _⟩
  · exact accounted.of_same_rows (deferred_chosen_reset_frame mem prepared now reset run).1
  · have keepSlot := present
    obtain ⟨count, counted, inside, observed⟩ := present
    obtain ⟨armed, arm, shaped⟩ := arm_deferred_first_fields
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row prepared.built.plan (effNow prepared now)
    obtain ⟨table, _, native, countAfter, _, readBack⟩ :=
      deferred_chosen_row mem laws.rows prepared now i row armed count
        selected counted inside observed arm
    have tableEq : after.rows = table :=
      congrArg (fun t : Tcp M Bf Rn Rw Ow => t.rows) (Library.ok_inj (run.symm.trans native))
    have kept : TcpEffect.waiter (deferRow armed) = TcpEffect.waiter row := by
      rcases shaped with shape | ⟨_, _, _, _, shape, _, _⟩ <;> (rw [shape]; rfl)
    intro j found ⟨count', counted', bound, read⟩ marked
    rw [tableEq, countAfter] at counted'
    obtain rfl := Library.ok_inj counted'
    rw [tableEq, readBack j] at read
    by_cases chosen : j = i
    · subst j
      rw [ite_eq_left rfl] at read
      obtain rfl := Option.some.inj (Library.ok_inj read)
      have sameName := congrArg Prod.fst kept
      have sameToken := congrArg Prod.snd kept
      change (deferRow armed).generation.val = row.generation.val at sameName
      change (deferRow armed).incarnation.wait_v6 = row.incarnation.wait_v6 at sameToken
      have sameId : slotRecordId i (deferRow armed) = slotRecordId i row := by
        unfold slotRecordId
        rw [UScalar.eq_of_val_eq sameName]
      rw [sameId, sameToken]
      exact accounted i row keepSlot (fun zero => marked (sameToken.trans zero))
    · rw [ite_eq_right chosen] at read
      exact accounted j found ⟨count, counted, bound, read⟩ marked

#print axioms WaitersAccounted.of_deferred

end TcpLayerTopJoin
