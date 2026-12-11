import FictionetLayerTcpCounted.Prepared
import TcpLayer.Effect.Tcp.QueueOwed
import TcpWork.Explore.Rows

/-! # What `Tcp.queue_owed` keeps of the table

It moves the owed ring only (`TcpEffect.queue_owed_effect`): the table is
kept. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem keeps_queue_owed {self : Tcp M Bf Rn Rw Ow} {owed : Owed}
    {p : Bool × Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.queue_owed mem self owed = ok p) :
    TableKeeps mem self.rows p.2.rows := by
  cases (TcpEffect.queue_owed_effect mem self owed p).mp h <;> exact TableKeeps.refl _

theorem Tcp.queue_owed.keeps {self : Tcp M Bf Rn Rw Ow} {owed : Owed}
    {p : Bool × Tcp M Bf Rn Rw Ow} {c : Nat} (h : (Tcp.queue_owed mem self owed).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows :=
  keeps_queue_owed ((Tcp.queue_owed.erase mem self owed p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
