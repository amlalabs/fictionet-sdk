import TcpLayer.Top.Calls.LeftAlone
import TcpLayer.Top.Calls.SegmentOnRecord

/-! # One segment that IP brings TCP

`Brought mem deviceMtu s s' pair x`: TCP at `s` is given the segment `x`, sound and without options, for the sockets of
`pair`, and is at `s'` after it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.Lookup TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

structure Brought (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : U32) (s s' : Tcp M Bf Rn Rw Ow)
    (pair : Lookup.Pair Address) (x : SegmentIn) : Prop where
  given : ∃ now b a src dst net seg, tcpArrivalEvidence deviceMtu b ∧ (tcpTakes mem).arrive s now b = ok (a, s') ∧
    (∀ done, tcpReadingWithSettle.below done (.record b) = .host (.segment src dst x)) ∧
    arrivedFor src dst x.bytes = pair ∧ network (arrivedFor src dst x.bytes) = some net ∧
    Received net x.bytes (.accept seg) ∧ Enters src x
  plain : optionArea x.bytes = []

end TcpTop
