import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # What a held Redirect stands on, from the checks that keep one

`handle_redirect` and `keep_redirect4` keep a Redirect only when its gateway is on a connected
network, is none of the host's addresses, and its path is not direct. `redirStands_of_checks`
reads those checks as IP's invariant states them (`IpInv0.redirStands`). -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerHost

/-- A gateway on a connected network that is no address the host holds, for a path that is not
direct, is what a held Redirect stands on. -/
theorem redirStands_of_checks (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (gw src dst : U32)
    (connected : (hostOf c e4 e6 g4 g6).onNet4 (natBytes 4 gw.val) = true)
    (another : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 gw.val) = false)
    (remote : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false) :
    (hostOf c e4 e6 g4 g6).onNet4 (natBytes 4 gw.val) = true ∧
      e4.all (fun e => decide (e.address ≠ gw)) = true ∧
      direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
  refine ⟨connected, ?_, remote⟩
  rw [hostOf_local4] at another
  refine List.all_eq_true.mpr fun e member => decide_eq_true fun same => ?_
  have differs := List.any_eq_false.mp another e member
  exact differs (by rw [same]; exact beq_self_eq_true _)

end IpLayerHost
