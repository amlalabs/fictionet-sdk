import RfcFormTcpCalls.Bridge
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Queue.QueueStays

/-! # What a segment that leaves, or is refused, makes of the replies owed

The replies stay owed, or the chosen one leaves the queue and the log's queue (`OwedAfter`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpEffect (OwedTaken QueueStays chosenOwed)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- After the step from `s` to `next` that logs `es`, `next` owes what `s` owed, or that without the chosen reply. -/
inductive OwedAfter (laws : TcpStorageLaws mem) (s next : Tcp M Bf Rn Rw Ow) (log es : List (CallsEv Msg)) : Prop
  | stays (same : QueueStays mem s next)
  | taken {st st' : OwedState} (state : owedState log = some st) (state' : owedState (log ++ es) = some st')
      (left : st'.replies = st.replies.eraseIdx (chosenOwed s).val)
      (queue : OwedTaken (owedLaw laws) s next.owed next.owed_start next.owed_len)

end TcpLayerTopRowsInvPlus
