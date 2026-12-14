import NetProofs.Lemmas.TopCore.Instances
import StackProofs.Lemmas.HeadlineJoinCore
import StackProofs.Lemmas.IpToldRecorded

/-! # The lessons of the `net` stack

IP is told by the transports (`StackIpLessons.ipTold`, its `pathTooBig`),
the transports learn TCP's lesson, else UDP's
(`StackHeadlineJoin.transportsLearn`), Link is told nothing
(`StackHeadlineJoin.linkTold`) and IP with the transports learns IP's lesson
toward Link, none (`StackHeadlineJoin.ipTransportsLearn`). -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace NetTopCore

/-- What the transports tell IP. -/
abbrev netTell₂ (R MB : Usize) := StackIpLessons.ipTold (IpMem R MB)

/-- What the transports learn: TCP's lesson, else UDP's. -/
abbrev netRead₂ {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  StackHeadlineJoin.transportsLearn tmem umem

/-- What Link is told: nothing. -/
abbrev netTell₁ := StackHeadlineJoin.linkTold

/-- What IP with the transports learns toward Link: IP's lesson, none. -/
abbrev netRead₁ {M Bf Rn Rw Ow UX UM UP UR UAD : Type} (R MB : Usize)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  StackHeadlineJoin.ipTransportsLearn (IpMem R MB) tmem umem

end NetTopCore
