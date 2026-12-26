import StackProofs.Top.Accept.FinalStands

/-! # No IPv6 next hop is `::` or `::1`

For a segment that Link refused in a call (`CallRan.hop6`), or before it (`Stood.hop6`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop StackAcceptJoin StackGlue.Poll TcpProtoSpec

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
  {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program}
  {r : Records} {step : Step} {why : StackBoundary.SendRefusal} {pair : Lookup.Pair HostForm.Address} {hop : List UInt8}
  {a : BitVec 128}

/-- The call named no such router. -/
theorem CallRan.routersStand (c : CallRan o s n call m next seen entries calls items g r step) : RoutersStand next :=
  have given := c.stood.with_.settings.given
  c.stood.routers.step c.stood.with_.reached c.there c.ordered.valid.follows c.saw c.ran.shown c.stood.settings.addresses
    (given.routes ▸ given.routers)

/-- **In a call**, at the moment IP asked Link for the hop. -/
theorem CallRan.hop6 (c : CallRan o s n call m next seen entries calls items g r step)
    (refused : IpRefused m.base.ipCfg (PublicObservation.ipSteps seen) why pair hop)
    (v6 : pair.remoteSocket.address = .v6 a) : Station6 hop := by
  refine c.routersStand.hop6 c.there (why := why) (pair := pair) ?_ v6
  rw [c.ordered.valid.follows.base, c.ordered.valid.follows.ipLog]
  exact refused.mono (List.subset_append_right ..)

/-- **Between two calls**, for what is on record. -/
theorem Stood.hop6 (stood : Stood o s n before m g r) (refused : IpRefused s.ip r.ipLog why pair hop)
    (v6 : pair.remoteSocket.address = .v6 a) : Station6 hop :=
  stood.routers.hop6 stood.with_.reached (stood.with_.holds.ip ▸ stood.with_.records.ipLog ▸ refused) v6

#print axioms CallRan.hop6
#print axioms Stood.hop6

end StackAccept
