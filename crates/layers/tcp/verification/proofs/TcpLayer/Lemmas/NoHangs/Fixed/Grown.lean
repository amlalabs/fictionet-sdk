import TcpLayer.Lemmas.NoHangs.Fixed.HostKept
import TcpLayer.Lemmas.Timers.Burst.Grown

/-! # `Tcp::grow_sent` keeps the host

The arena counts that `Fixed` names are of the send buffer and of the scoreboard, not of the sent
packets. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerFlight TcpLayerTopInv
open TcpLayerSackInv (tablePlaces)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s after : Tcp M Bf Rn Rw Ow}
  {chosen : Prepared}

theorem HostKept.of_grow_sent (laws : TcpStorageLaws mem) {scope : Scope}
    (run : Tcp.grow_sent mem s chosen = ok after) : HostKept mem scope s after := by
  have reads := grow_sent_reads laws run
  rw [Tcp.grow_sent_rest mem run]
  refine (HostKept.refl s).of_frame ⟨(grow_sent_grown laws run).count, funext fun k => ?_, funext fun i => ?_,
    fun i row now => ?_⟩
  · unfold placeTicks
    rw [grow_sent_rowsCount laws run, grow_sent_rowVal laws run (capTicks mem) k]
  · unfold tablePlaces
    rcases reads i with same | ⟨old, _, before, now, _, _, _, rfl⟩
    · rw [same]
    · simp only [now, before, bind_ok, Option.map_some]
  · rcases reads i with same | ⟨old, _, before, now', _, _, _, rfl⟩
    · exact ⟨row, same.symm.trans now, .same rfl rfl, .same rfl, .same rfl⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (now'.symm.trans now))
      exact ⟨old, before, .same rfl rfl, .same rfl, .same rfl⟩

end TcpLayerNoHangs
