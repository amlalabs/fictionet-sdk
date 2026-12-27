module

public import WireProofs.Lemmas.Setup

@[expose] public section

/-! # Field-indexed parts of a `Config`

Names every field of `NetSetup.Config` (`ConfigPart`) and states when two
configurations agree on a part (`ConfigPart.Same`) or on every part outside a
changed list (`ConfigSameExcept`).
-/

namespace WireRecord

open NetSetup

/-- Each stored field of `NetSetup.Config`. -/
inductive ConfigPart where
  | ports
  | links
  | gateways
  | routing
  deriving DecidableEq

/-- Two configurations agree on field `p`. -/
def ConfigPart.Same (p : ConfigPart) (a b : Config) : Prop :=
  match p with
  | .ports => a.ports = b.ports
  | .links => a.links = b.links
  | .gateways => a.gateways = b.gateways
  | .routing => a.routing = b.routing

/-- Two configurations agree on every field outside `changed`. -/
def ConfigSameExcept (changed : List ConfigPart) (a b : Config) : Prop :=
  ∀ p : ConfigPart, p ∉ changed → p.Same a b

theorem ConfigSameExcept.ports {changed : List ConfigPart} {a b : Config}
    (h : ConfigSameExcept changed a b) (hp : .ports ∉ changed) : a.ports = b.ports :=
  h .ports hp

theorem ConfigSameExcept.links {changed : List ConfigPart} {a b : Config}
    (h : ConfigSameExcept changed a b) (hp : .links ∉ changed) : a.links = b.links :=
  h .links hp

theorem ConfigSameExcept.gateways {changed : List ConfigPart} {a b : Config}
    (h : ConfigSameExcept changed a b) (hp : .gateways ∉ changed) : a.gateways = b.gateways :=
  h .gateways hp

theorem ConfigSameExcept.routing {changed : List ConfigPart} {a b : Config}
    (h : ConfigSameExcept changed a b) (hp : .routing ∉ changed) : a.routing = b.routing :=
  h .routing hp

end WireRecord
