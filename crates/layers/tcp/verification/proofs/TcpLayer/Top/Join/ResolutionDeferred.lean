import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Top.Join.DeferredRow
import TcpLayer.Top.Join.RowsKeptResolution

/-! Ordinary deferral keeps each row's holder and waiter, at any host. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstHost TcpLayerTopTimersChosen

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {origin before after : Tcp M Bf Rn Rw Ow}

theorem RowsKept.of_deferred (laws : TcpStorageLaws mem) {now : U64} (held : RowsKept mem origin before)
    (run : (tcpTakes mem).LayerInst.deferred before now = ok after) : RowsKept mem origin after :=
  held.trans <| (RowsRel.of_deferred laws run).mono fun _ old _ => by
    rintro (rfl | ⟨-, armed, arm, rfl⟩)
    · exact .refl _
    · obtain ⟨_, again, shape⟩ := TcpEffect.arm_deferred_first_cases _ _ _ _ old _ _
      rw [Library.ok_inj (again.symm.trans arm)] at shape
      have kept : TcpEffect.Keeps (deferRow armed) old := by
        rcases shape with shape | ⟨_, shape⟩ <;> (rw [shape]; keeps_row)
      exact .of_waiter kept

/-- After `prepare` chose a segment, putting it off keeps the wait marker too. -/
theorem RowsRel.of_prepared_deferred
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow}
    {events : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (run : (tcpTakes mem).LayerInst.deferred prepared now = ok after) :
    RowsRel mem (fun _ old row => SameHolder old row ∧ row.incarnation.wait_v6 = old.incarnation.wait_v6)
      prepared after := by
  obtain ⟨_, _, chosen⟩ := prepare_retry_flight_spec now rel prep
  exact .of_deferred_chosen laws ((chosen hd rfl).imp_right fun ⟨i, row, selected, present, _⟩ =>
    ⟨i, row, selected, present⟩) run

#print axioms RowsKept.of_deferred

end TcpLayerTopJoin
