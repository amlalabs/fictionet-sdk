import IpLayer.Top.Form.Commit
import IpLayer.Top.Form.Groups
import IpLayer.Top.Form.State

/-! The calls that change a setting of a running IP host: `any_ip`, the multicast groups it
has joined, and the IPv4 reassembly timeout. Each is one event of the RFC model; the first two
are silent, the timeout is IP's own setter call (`Whole.Ev.setReassemblyTimeout`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- What a change of `any_ip` reads of the host besides the state's own fields: the IPv6
router and addresses as native values, the Redirect in force, the call's clock and the
host's. -/
structure IpAnyIpReading where
  gateway6 : U128
  addrs6 : Addresses6
  redirect : Option (U32 × U32 × U8 × U32)
  router4 : U32
  now : U64
  stored : U64

/-- The later of the two clocks: the one owed messages are checked at. -/
def IpAnyIpReading.clock (reading : IpAnyIpReading) : U64 :=
  core.cmp.impls.OrdU64.max reading.now reading.stored

/-- The reading is the state's. A path with another first hop than the default router can
only be the Redirect's. -/
structure IpAnyIpReading.Fits (reading : IpAnyIpReading) (st : IpEvolvedState) : Prop where
  held : st.q.six.held = reading.addrs6.held.map cidr6Of
  networks : st.q.six.configured.map (·.cidr) = reading.addrs6.configured.map cidr6Of
  router : st.q.six.defaultRouter = routerOf reading.gateway6
  clock : reading.stored.val = st.q.aged
  inForce : ∀ rs rd rt rg, reading.redirect = some (rs, rd, rt, rg) →
    st.q.paths.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
      some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val, some (natBytes 4 reading.router4.val)⟩
  named : ∀ entry ∈ st.q.paths.routes, entry.key.ipv6 = false →
    entry ∈ redirectRoutes reading.router4 reading.redirect ∨ entry.gateway = natBytes 4 st.gateway4.val

/-- The host as it reads with `any_ip` set to `on`. -/
def IpAnyIpReading.view (reading : IpAnyIpReading) (c₀ : Config) (st : IpEvolvedState)
    (on : Bool) : IpAdmissionView where
  config := { st.settings c₀ with
    gateway4 := st.gateway4, gateway6 := reading.gateway6, any_ip := on }
  addresses4 := st.addrs4
  addresses6 := reading.addrs6
  routes4 := st.routes4
  routes6 := st.routes6
  default4 := st.default4
  default6 := st.default6
  redirect4 := reading.redirect
  router4 := reading.router4
  stored := reading.stored

/-- The state after `any_ip` is set to `on`: the setting, and the messages still owed, each
checked again with it (its source still one the host sends from, its next hop the present
one). No message is added. -/
def IpAnyIpReading.state (reading : IpAnyIpReading) (c₀ : Config) (st : IpEvolvedState)
    (on : Bool) : IpEvolvedState :=
  { st with
    anyIp := on
    q := { st.q with
      owed := st.q.owed.filterMap ((reading.view c₀ st on).recheckBoth reading.clock) } }

/-- A group call: its answer, the tables after it, the IPv6 addresses held (native values),
which give the source of an MLD message, and the message it left owed, if any. A call that
answers yes leaves none when the ring is full. -/
structure IpGroupCall where
  call : MulticastCall
  answer : Bool
  groups4 : List U32
  groups6 : List U128
  addrs6 : List Cidr6
  born : Option StackBoundary.Frame

/-- The state after the call: the tables, and one message owed, last, if the call answered
yes and the ring has a place. -/
def IpGroupCall.state (change : IpGroupCall) (st : IpEvolvedState) : IpEvolvedState :=
  { st with
    groups4 := change.groups4
    groups6 := change.groups6
    q := { st.q with
      owed := st.q.owed ++
        if change.answer = true ∧ st.q.owed.length < st.q.ring
        then [change.call.frameFrom st.addrs4 change.addrs6] else [] } }

/-- The calls that change a setting. -/
inductive IpSettingEv where
  | anyIp (on : Bool) (reading : IpAnyIpReading)
  | group (change : IpGroupCall)
  /-- `Stack::set_reassembly_timeout` of `ms` milliseconds, answered `ok`: true when IP took the timeout. -/
  | timeout (ms : U64) (ok : Bool)

/-- The message a group call leaves owed in the state it finds. -/
def IpGroupCall.bornIn (change : IpGroupCall) (st : IpEvolvedState) : Option StackBoundary.Frame :=
  if change.answer = true ∧ st.q.owed.length < st.q.ring
  then some (change.call.frameFrom st.addrs4 change.addrs6) else none

/-- What each of them does. -/
def IpSettingStep (c₀ : Config) (st : IpEvolvedState) : IpSettingEv → IpEvolvedState → Prop
  | .anyIp on reading, st' => reading.Fits st ∧ st' = reading.state c₀ st on
  | .group change, st' =>
      change.call.Tables c₀.mtu st.groups4 st.groups6 change.answer change.groups4 change.groups6 ∧
      st.q.six.held = change.addrs6.map cidr6Of ∧ change.born = change.bornIn st ∧
      st' = change.state st
  | .timeout ms ok, st' =>
      ∃ q', Whole.HostStep (st.hosts c₀) ipChoices st.q (.setReassemblyTimeout ms.val ok) q' ∧
        st' = { st with timeout4 := if ok then ms else st.timeout4, q := q' }

end IpLayerTop
