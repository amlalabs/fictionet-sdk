import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Top.Join.RoomMade

/-! # A silent step of the whole IPv4 host, by name

`QuietStep`: the whole host takes event `ev` from `q0` to `q'` with nothing
below, above, up or down, at time `t` if at all; the layer state `s'` then
keeps `IpInv` with `q'`, and `q'` keeps `q`'s IPv4 send and IPv6 error logs. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The whole host steps silently from `q0` by `ev` to `q'`, at time `t` if at all; `s'` keeps
`IpInv` with `q'`, and `q'` keeps `q`'s send and error logs. It takes the counters of IPv4 Identifications from `i` to
those of `s'`. -/
structure QuietStep
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (q : Whole.State) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (i : Whole.Ids4) (q0 : Whole.State) (ev : Whole.Ev) (q' : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 ev q'
  ids : IpLayerId4.IdsStep c q0 i ev q' (IpLayerId4.hostIds s'.host)
  silent : IpLayerFrontFitting.SilentForPath (hostOf c e4 e6 g4 g6) q0 ev := by exact trivial
  /-- It keeps no IPv6 packet put together from fragments. -/
  not_kept : ∀ now k p group position field, ev ≠ .completeReasmFrag6 now k p group position field := by nofun
  below_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = []
  above_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above ev = []
  up_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = []
  down_nil : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down ev = []
  time_ok : ((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none ∨
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some t)
  inv : IpInv mem c e4 e6 g4 g6 s' q'
  sent4_eq : q'.sent4 = q.sent4
  errors6_eq : q'.errors6 = q.errors6

end IpLayerV4
