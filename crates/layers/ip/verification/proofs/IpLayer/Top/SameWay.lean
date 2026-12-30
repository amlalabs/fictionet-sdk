import IpLayer.Lemmas.Queue.SameWay

/-! # The fragments of one datagram owed go one way -/

open fictionet_layer_ip
open FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {fs : List StackBoundary.Frame}

theorem Owes.sameWay (owes : Owes mem q fs) : SameWay fs :=
  owes.followed.imp fun _ _ follows later => ⟨(follows later).path, (follows later).hop⟩

end IpLayerQueue
