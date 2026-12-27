import Library
import FictionetLayerTcpCounted.Tcp_clear_deferred_loop
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpWork.Keeps.TcpClearDeferred
import FictionetLayerTcpCounted.Tcp_maybe_clear_deferred

/-! # What `Tcp.maybe_clear_deferred` keeps of the table

It runs `Tcp.clear_deferred`, or nothing
(`TcpEffect.Tcp.maybe_clear_deferred_eq`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem keeps_maybe_clear_deferred {self out : Tcp M Bf Rn Rw Ow} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.Tcp.maybe_clear_deferred mem self now = ok out) :
    TableKeeps mem self.rows out.rows := by
  rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at h
  split at h
  · exact keeps_clear_deferred hRows h
  · obtain rfl := Library.ok_inj h
    exact TableKeeps.refl _

include hRows in
theorem Tcp.maybe_clear_deferred.keeps {self out : Tcp M Bf Rn Rw Ow} {now : Std.U64} {c : Nat}
    (h : (Tcp.maybe_clear_deferred mem self now).run = ok (out, c)) :
    TableKeeps mem self.rows out.rows :=
  keeps_maybe_clear_deferred hRows ((Tcp.maybe_clear_deferred.erase mem self now out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
