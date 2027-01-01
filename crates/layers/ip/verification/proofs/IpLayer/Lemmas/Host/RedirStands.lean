import IpLayer.Lemmas.Host.StaticHop4

/-! # What a held Redirect stands on -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerHost

/-- A Redirect to `gateway` for the path from `src` to `dst`, in the place of `router`, stands in a host without static
routes: its gateway is on a connected network and no address of the host, its source is one, its path is off the link,
and `router` is the default gateway (`handle_redirect` and `keep_redirect4` take one only so, RFC 1122 3.2.2.2). -/
structure RedirStands (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (gateway router src dst : U32) : Prop where
  connected : (hostOf c e4 e6 g4 g6).onNet4 (natBytes 4 gateway.val) = true
  another : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 gateway.val) = false
  own : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 src.val) = true
  remote : direct4 (hostOf c e4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false
  router : router = c.gateway4

/-- Its source is an address of the host, so none that the host only takes in. -/
theorem RedirStands.far {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {gateway router src dst : U32} (h : RedirStands c e4 e6 g4 g6 gateway router src dst) :
    takenDirect4 e4 src dst = false := by
  have own := h.own
  rw [hostOf_local4, List.any_eq_true] at own
  obtain ⟨e, inside, same⟩ := own
  have held : e4.any (fun c => decide (c.address = src)) = true := List.any_eq_true.mpr ⟨e, inside, decide_eq_true
    (UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (beq_iff_eq.mp same).symm))⟩
  simp [takenDirect4, held]

/-- The routes give the router in whose place it stands. -/
theorem RedirStands.routed {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {gateway router src dst : U32} (h : RedirStands c e4 e6 g4 g6 gateway router src dst)
    (configured : c.gateway4 ≠ 0#u32) (usable : bcastHop4 e4 c.gateway4 = false) :
    staticOrDefault4 c e4 none = some router :=
  staticOrDefault4_none_eq_some.mpr ⟨configured, usable, h.router⟩

end IpLayerHost
