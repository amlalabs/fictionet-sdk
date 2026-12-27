import TcpLayer.Lemmas.Late.RowWake
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Wake.PutOff

/-! # While a connection is put off, TCP asks to be woken

`wake_set_by_put_off`: the wake is then not never, though it may be the last time there is. The layer below asks to be
woken for what it waits for. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64} {nm : Nat}

theorem wake_set_by_put_off (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) (put : PutOff mem s nm) : w.val ≠ U64.max := by
  obtain ⟨-, i, row, slot, -, open_, marked⟩ := put
  obtain ⟨_, base, -⟩ := rel.2
  obtain ⟨_, -, rows, -⟩ := base.witness
  have waits := base.toRel.host_queue.deferred_rows_sync ⟨i, row, slot, open_, marked⟩
  have some_ : (s.deferred_mask != 0#u8) = true := bne_iff_ne.mpr fun none_ => waits (by simp [none_])
  obtain ⟨count, counted, inside, read⟩ := slot
  obtain ⟨_, run', -, early⟩ := TcpLayerTopTimersWakeStep.earliest_deferred_with_bounds mem laws.rows s count counted
    (fun _ _ inside read =>
      TcpLayerTopTimersPlan.planOf_total mem laws config key rows.rows ⟨count, counted, inside, read⟩)
    _ ((owedLaw laws).as_ref s.owed)
  change Tcp.earliest mem s = ok w at run
  simp only [TcpEffect.Tcp.earliest_eq, lift, bind_ok, some_, ↓reduceIte] at run
  have := U64.max_eq
  split at run
  · obtain rfl := Library.ok_inj run
    simp [this]
  · obtain rfl := Library.ok_inj (run'.symm.trans run)
    have less := (early i row inside read ⟨bne_iff_ne.mpr waits, marked⟩).1
    rw [seq.FAR_val] at less
    omega

end TcpTop
