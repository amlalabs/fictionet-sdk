module

public import WireProofs.Lemmas.Model

@[expose] public section

/-! # Creating a machine from a spec configuration

`create` does what a program does: it makes the links and the routes with
`Link::new`, `Link::gateway` and `Cidr::new`, asks `Size::of` for the nodes,
and hands it all to `Network::new`. Only the numbers and the containers are
made here; every call is the translated one.
-/

open Aeneas Aeneas.Std Result
open fictionet_core NetSetup NetLookupBuild NetModel

namespace NetCreate

/-- A natural number as a machine integer, when it fits. -/
def scalarOf (ty : UScalarTy) (n : Nat) : Option (UScalar ty) :=
  if h : n < 2 ^ ty.numBits then some (UScalar.ofNatCore n h) else none

def need {α : Type} : Option α → Result α
  | some a => ok a
  | none => fail .panic

/-- A list as a slice, as much of it as a slice holds. -/
def sliceOf {α : Type} (l : List α) : Slice α := Slice.from (l.take Usize.max) (by simp)

/-- The link of a port, with an empty row for each packet it holds. -/
def linkOf (gateways : List NetworkSpec.Port) (at_ : NetworkSpec.Link × Nat) : Result Link := do
  let delay ← need (scalarOf .U64 at_.1.delay)
  let link ← fictionet_wire.setup.Link.new delay (sliceOf (List.replicate at_.1.holds none))
  if at_.2 ∈ gateways then fictionet_wire.setup.Link.impl.gateway link else ok link

def addressOf : NetworkSpec.Address → Option fictionet_core.addresses.Address
  | .v4 n => (scalarOf .U32 n).map (fun x => .V4 (core.num.U32.to_be_bytes x))
  | .v6 n => (scalarOf .U128 n).map (fun x => .V6 (core.num.U128.to_be_bytes x))

def routeOf (r : NetworkSpec.Route) : Result (fictionet_core.addresses.Cidr × Usize) := do
  let address ← need (addressOf r.network.address)
  let length ← need (scalarOf .U8 r.network.length)
  let port ← need (scalarOf .Usize r.port)
  let network ← fictionet_core.addresses.Cidr.new address length
  match network with
  | .Ok network => ok (network, port)
  | .Err _ => fail .panic

/-- The configuration as links and routes, with the nodes `Size::of` says the
routes need. -/
def setupOf (c : NetworkSpec.Config) : Result Setup := do
  let links ← c.links.zipIdx.mapM' (linkOf c.gateways)
  let routes ← c.routes.mapM' routeOf
  let size ← fictionet_wire.setup.Size.of (sliceOf routes)
  let size ← need size
  ok (fictionet_wire.setup.Setup.mk (sliceOf links) (sliceOf routes)
    (sliceOf (List.replicate size.v4_nodes.val fictionet_wire.lookup.Node.LEAF))
    (sliceOf (List.replicate size.v6_nodes.val fictionet_wire.lookup.Node.LEAF)))

/-- The configuration's sizes fit a machine word. -/
structure Room (c : NetworkSpec.Config) : Prop where
  links : c.links.length ≤ Usize.max
  holds : ∀ l ∈ c.links, l.holds ≤ Usize.max
  routes : c.routes.length ≤ Usize.max
  v4 : 1 + 32 * routesOf false c.routes ≤ Usize.max
  v6 : 1 + 128 * routesOf true c.routes ≤ Usize.max

instance (c : NetworkSpec.Config) : Decidable (Room c) :=
  decidable_of_iff (c.links.length ≤ Usize.max ∧ (∀ l ∈ c.links, l.holds ≤ Usize.max) ∧
      c.routes.length ≤ Usize.max ∧ 1 + 32 * routesOf false c.routes ≤ Usize.max ∧
      1 + 128 * routesOf true c.routes ≤ Usize.max)
    ⟨fun ⟨links, holds, routes, v4, v6⟩ => ⟨links, holds, routes, v4, v6⟩,
      fun h => ⟨h.links, h.holds, h.routes, h.v4, h.v6⟩⟩

/-- A call's value, if it returns one. -/
def toOption {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok a => some a
  | _ => none

/-- Creating: the setup of a configuration with room, handed to
`Network::new`. -/
def create (c : NetworkSpec.Config) : Option Net :=
  if Room c then
    toOption (do
      let setup ← setupOf c
      let made ← fictionet_wire.Network.new mem setup
      match made with
      | .Ok m => ok m
      | .Err _ => fail .panic)
  else none

end NetCreate
