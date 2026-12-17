import StackProofs.Top.Glue.PollEntryIpConfiguredState

/-! An IPv6 message of at most 1,280 octets fits the path limit of a host that may have
been configured with a Redirect in force. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- `fitsCurrentLink6` from `ConfiguredPaths`: the limit reads the learned path MTUs and
no cached route. -/
theorem ConfiguredPaths.fitsCurrentLink6 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {redirect : Option (U32 × U32 × U8 × U32)}
    {q : Whole.State} (paths : ConfiguredPaths c redirect q.paths)
    {k : PathKey} (six : k.ipv6 = true) {n : Nat} (small : n ≤ min c.mtu.val 1280)
    (floor : min c.mtu.val 1280 ≤ (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6)
    (bounded : (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val) :
    n ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) k) :=
  IpLayerSend.fitsCurrentLink6 (redir := none) (q := { q with paths := { q.paths with routes := [] } }) six
    ⟨paths.failed, paths.learned, (fun _ h => nomatch h), fun _ _ _ _ h => nomatch h⟩ small floor bounded

#print axioms ConfiguredPaths.fitsCurrentLink6

end StackGlue.Poll
