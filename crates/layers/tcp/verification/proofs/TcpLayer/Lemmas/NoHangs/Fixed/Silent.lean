import TcpLayer.Lemmas.NoHangs.Fixed.HostKept

/-! # A call that hands nothing down takes no reply from the queue -/

open fictionet_layer_tcp
open TcpEffect (QueueStays)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}

/-- A call that sends nothing. -/
def Scope.silent : Scope := ⟨0, True, False, True⟩

/-- It leaves the replies owed in their places. -/
theorem HostKept.queue (kept : HostKept mem .silent s s') : QueueStays mem s s' := kept.stays id

/-- A call that sends nothing and takes no SYN. -/
def Scope.still : Scope := ⟨0, True, False, False⟩

end TcpLayerNoHangs
