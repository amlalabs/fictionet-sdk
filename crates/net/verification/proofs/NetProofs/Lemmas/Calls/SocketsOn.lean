import FictionetNet

/-! # The UDP table read and written through a view that also holds the interface

`net.udp_mut(..)` holds a `SocketsOn`: the table, and the interface that sends for it.
Its own `Deref` and `DerefMut` reach the table. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace NetCalls

/-- `SocketsOn`'s `Deref` is that of the reference it holds the table by. -/
theorem sockets_on_deref_eq {S K Table : Type} (inst : core.ops.deref.Deref S Table)
    (held : fictionet_net.net.view.SocketsOn S K) :
    fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDeref.deref inst held = inst.deref held.sockets := by
  unfold fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDeref.deref
  rfl

/-- `SocketsOn`'s `DerefMut` is that of the reference it holds the table by; the
interface beside it stays. -/
theorem sockets_on_deref_mut_eq {S K Table : Type} (inst : core.ops.deref.DerefMut S Table)
    (held : fictionet_net.net.view.SocketsOn S K) :
    fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDerefMut.deref_mut inst held = (do
      let lent ← inst.deref_mut held.sockets
      ok (lent.1, fun left => { held with sockets := lent.2 left })) := by
  unfold fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDerefMut.deref_mut
  rfl

end NetCalls
