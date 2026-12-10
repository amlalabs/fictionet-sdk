import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The rows and the owed ring, read off the invariant

Under `TcpTopInvPlus` the row table's `count` answers: `n` rows, at least
the configured connections. The owed ring is read through its storage law:
its `O` places are the slice `as_ref` gives. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
  {h : List LayerEv}

/-- The row table's count answers, with at least the configured rows. -/
theorem rows_count (inv : TcpTopInvPlus mem laws config key cookieKey s l h) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
      config.connections.val ≤ n.val := by
  obtain ⟨_, _, hr, _⟩ := inv.witness
  exact hr.1.count_ok

/-- The owed ring's places: the slice `as_ref` gives is its storage view. -/
theorem owed_places (laws : TcpStorageLaws mem) (t : Ow) (p : Slice Owed)
    (hp : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref t = ok p) :
    p.length = ((owedLaw laws).view t).length := by
  rw [(owedLaw laws).as_ref t, ok.injEq] at hp
  rw [hp]

end StackWork.Tcp
