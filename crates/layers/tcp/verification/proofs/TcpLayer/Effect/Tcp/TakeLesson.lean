import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Lemmas.Queue.ArriveKeeps
import TcpLayer.Lemmas.Queue.PrepareLesson

/-! # TCP segments preserve the pending path lesson

The segment path can enqueue reports and resets, but only the separate ICMP arrival sets `aside`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M B E R O : Type} (mem : memory.Memory M B E R O)
  {s t : Tcp M B E R O} {now : U64}

/-- `Tcp::arrive_ready` preserves the pending lesson and the mark for a segment. -/
theorem arrive_ready_transport_keeps_aside {protocol : U8}
    {packet : fictionet_interface_datagrams.Datagram (Slice U8)} {answer : _}
    (run : Tcp.arrive_ready mem s now (.Upward (.Transport protocol packet)) = ok (answer, t)) :
    aside t = aside s :=
  TcpLayerQueue.arrive_ready_transport_keeps (aside_owed_only mem (aside s))
    (fun queued held => (queueOwed_keeps_aside mem queued).trans held) run rfl

end TcpEffect.PathLesson
