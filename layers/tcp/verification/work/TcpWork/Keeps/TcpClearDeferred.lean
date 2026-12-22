import Library
import FictionetLayerTcpCounted.Tcp_clear_deferred_loop
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpWork.Keeps.TcpClearDeferredLoop
import FictionetLayerTcpCounted.Tcp_maybe_clear_deferred

/-! # What `Tcp.clear_deferred` keeps of the table

It runs `Tcp.clear_deferred_loop` over the rows, or nothing
(`TcpEffect.Tcp.clear_deferred_eq`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem keeps_clear_deferred {self out : Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.clear_deferred mem self = ok out) :
    TableKeeps mem self.rows out.rows := by
  rw [TcpEffect.Tcp.clear_deferred_eq] at h
  simp only [Std.lift, bind_ok] at h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, ht, h⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h
    exact keeps_clear_deferred_loop hRows ht
  · obtain rfl := Library.ok_inj h
    exact TableKeeps.refl _

include hRows in
theorem Tcp.clear_deferred.keeps {self out : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.clear_deferred mem self).run = ok (out, c)) : TableKeeps mem self.rows out.rows :=
  keeps_clear_deferred hRows ((Tcp.clear_deferred.erase mem self out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
