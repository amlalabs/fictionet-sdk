import TcpLayer.Lemmas.Flight.Rehoused
import TcpLayer.Top.Join.RowsKept

/-! # The rows after `Tcp::grow_sent` -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerFlight TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
  {chosen : Prepared}

theorem RowsRel.of_grow_sent (laws : TcpStorageLaws mem) (run : Tcp.grow_sent mem before chosen = ok after) :
    RowsRel mem (fun _ => Rehoused) before after :=
  .of_reads (fun _ _ => ⟨_, _, _, rfl⟩) (grow_sent_grown laws run).count (grow_sent_reads laws run)

theorem SameHolder.of_rehoused {B E : Type} {old : conn.Conn B E} {arena capacity head} :
    SameHolder old { old with flight := { old.flight with arena, capacity, head } } :=
  .of_waiter (by keeps_row)

theorem RowsKept.of_grow_sent (laws : TcpStorageLaws mem) (run : Tcp.grow_sent mem before chosen = ok after) :
    RowsKept mem before after :=
  (RowsRel.of_grow_sent laws run).mono fun _ _ _ ⟨_, _, _, same⟩ => same ▸ .of_rehoused

end TcpLayerTopJoin
