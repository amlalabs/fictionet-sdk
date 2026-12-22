import StackProofs.Top.Glue.PollEntryIpEvolvedState
import StackProofs.Top.Glue.PollPublicMulticastApplicationState

/-! The calls that change a setting of a running IP host: `any_ip`, the multicast groups it
has joined, and the IPv4 reassembly timeout. Each is one event of the RFC model; the first two
are silent, the timeout is IP's own setter call (`Whole.Ev.setReassemblyTimeout`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- What a change of `any_ip` reads of the host besides the state's own fields: the IPv6
router and addresses as native values, the Redirect in force, the call's clock and the
host's. -/
structure IpAnyIpReading where
  gateway6 : U128
  addrs6 : List Cidr6
  redirect : Option (U32 × U32 × U8 × U32)
  now : U64
  stored : U64

/-- The later of the two clocks: the one owed messages are checked at. -/
def IpAnyIpReading.clock (reading : IpAnyIpReading) : U64 :=
  core.cmp.impls.OrdU64.max reading.now reading.stored

/-- The reading is the state's. A path with another first hop than the default router can
only be the Redirect's. -/
structure IpAnyIpReading.Fits (reading : IpAnyIpReading) (st : IpEvolvedState) : Prop where
  held : st.q.six.held = reading.addrs6.map cidr6Of
  router : st.q.six.defaultRouter = routerOf reading.gateway6
  clock : reading.stored.val = st.q.aged
  inForce : ∀ rs rd rt rg, reading.redirect = some (rs, rd, rt, rg) →
    st.q.paths.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
      some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩
  named : ∀ entry ∈ st.q.paths.routes, entry.key.ipv6 = false →
    entry ∈ redirectRoutes reading.redirect ∨ entry.gateway = natBytes 4 st.gateway4.val

/-- The host as it reads with `any_ip` set to `on`. -/
def IpAnyIpReading.view (reading : IpAnyIpReading) (c₀ : Config) (st : IpEvolvedState)
    (on : Bool) : IpAdmissionView where
  config := { st.settings c₀ with
    gateway4 := st.gateway4, gateway6 := reading.gateway6, any_ip := on }
  addresses4 := st.addrs4
  addresses6 := reading.addrs6
  routes4 := st.routes4
  routes6 := st.routes6
  redirect4 := reading.redirect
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

/-- The octets of a group call's message, from the addresses held. -/
def MulticastCall.octetsFrom (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    MulticastCall → List UInt8
  | .join4 group => igmpPacket .v2Report ((addrs4.head?.map (·.address)).getD 0#u32) group group
  | .leave4 group =>
    igmpPacket .leave ((addrs4.head?.map (·.address)).getD 0#u32) igmp.ALL_ROUTERS group
  | .join6 group => mldPacket .changeToExclude (linkLocalSource6 addrs6) group
  | .leave6 group => mldPacket .changeToInclude (linkLocalSource6 addrs6) group

/-- The frame a group call leaves owed. -/
def MulticastCall.frameFrom (addrs4 : List Cidr4) (addrs6 : List Cidr6) (call : MulticastCall) :
    StackBoundary.Frame :=
  ⟨addrOf call.hop, call.octetsFrom addrs4 addrs6, 0⟩

/-- What a group call answers, and the two tables after it. -/
def MulticastCall.Tables (old4 : List U32) (old6 : List U128) (answer : Bool) (new4 : List U32)
    (new6 : List U128) : MulticastCall → Prop
  | .join4 group => GroupJoin (igmpReportableGroup group.bv) group 8 old4 answer new4 ∧ new6 = old6
  | .leave4 group => GroupLeave (igmpReportableGroup group.bv) group old4 answer new4 ∧ new6 = old6
  | .join6 group => GroupJoin (mldReportableGroup group.bv) group 8 old6 answer new6 ∧ new4 = old4
  | .leave6 group => GroupLeave (mldReportableGroup group.bv) group old6 answer new6 ∧ new4 = old4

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

theorem IpGroupCall.state_owed (change : IpGroupCall) (st : IpEvolvedState) :
    (change.state st).q.owed = st.q.owed ++ (change.bornIn st).toList := by
  simp only [IpGroupCall.state, IpGroupCall.bornIn]
  split <;> rfl

/-- What each of them does. -/
def IpSettingStep (c₀ : Config) (st : IpEvolvedState) : IpSettingEv → IpEvolvedState → Prop
  | .anyIp on reading, st' => reading.Fits st ∧ st' = reading.state c₀ st on
  | .group change, st' =>
      change.call.Tables st.groups4 st.groups6 change.answer change.groups4 change.groups6 ∧
      st.q.six.held = change.addrs6.map cidr6Of ∧ change.born = change.bornIn st ∧
      st' = change.state st
  | .timeout ms ok, st' =>
      ∃ q', Whole.HostStep (st.hosts c₀) ipChoices st.q (.setReassemblyTimeout ms.val ok) q' ∧
        st' = { st with timeout4 := if ok then ms else st.timeout4, q := q' }

/-- The timeout call: IP answers whether `reassemblyTimeoutOk` takes the timeout, and only a
timeout it takes is stored, in the model's setting and in the RFC state. -/
theorem IpSettingStep.timeout_iff {c₀ : Config} {st st' : IpEvolvedState} {ms : U64} {ok : Bool} :
    IpSettingStep c₀ st (.timeout ms ok) st' ↔
      ok = RfcFormIpReading.reassemblyTimeoutOk ms.val ∧
        st' = if ok then { st with timeout4 := ms, q := { st.q with timeout4 := ms.val } } else st := by
  constructor
  · rintro ⟨q', ⟨answer, ⟨taken, rfl⟩ | ⟨refused, rfl⟩⟩, rfl⟩
    · have yes : ok = true := answer.trans taken
      subst yes
      exact ⟨answer, rfl⟩
    · have no : ok = false := answer.trans refused
      subst no
      exact ⟨answer, rfl⟩
  · rintro ⟨answer, rfl⟩
    subst answer
    cases taken : RfcFormIpReading.reassemblyTimeoutOk ms.val
    · exact ⟨st.q, ⟨taken.symm, .inr ⟨taken, rfl⟩⟩, rfl⟩
    · exact ⟨_, ⟨taken.symm, .inl ⟨taken, rfl⟩⟩, rfl⟩

/-- What no such call touches: addresses, routes, the reassemblies, the IPv6 table, the
loopback setting and the IPv4 default gateway. -/
structure IpSettingKept (st st' : IpEvolvedState) : Prop where
  gateway4 : st'.gateway4 = st.gateway4
  addrs4 : st'.addrs4 = st.addrs4
  routes4 : st'.routes4 = st.routes4
  routes6 : st'.routes6 = st.routes6
  reasm : st'.q.reasm = st.q.reasm
  heldKey : st'.q.held = st.q.held
  six : st'.q.six = st.q.six
  loopback : st'.q.loopback = st.q.loopback
  qGateway4 : st'.q.gateway4 = st.q.gateway4

theorem IpSettingStep.kept {c₀ : Config} {st st' : IpEvolvedState} {ev : IpSettingEv}
    (step : IpSettingStep c₀ st ev st') : IpSettingKept st st' := by
  cases ev with
  | anyIp => obtain ⟨_, rfl⟩ := step; constructor <;> rfl
  | group => obtain ⟨_, _, _, rfl⟩ := step; constructor <;> rfl
  | timeout =>
    obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.mp step
    split <;> constructor <;> rfl

/-- The calls other than the timeout keep the timeout, in the model's setting and in the RFC
state. -/
theorem IpSettingStep.timeout_kept {c₀ : Config} {st st' : IpEvolvedState} {ev : IpSettingEv}
    (step : IpSettingStep c₀ st ev st') (other : ∀ ms ok, ev ≠ .timeout ms ok) :
    st'.timeout4 = st.timeout4 ∧ st'.q.timeout4 = st.q.timeout4 := by
  cases ev with
  | anyIp => obtain ⟨_, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | group => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | timeout ms ok => exact absurd rfl (other ms ok)

#print axioms IpSettingStep.timeout_iff
#print axioms IpSettingStep.kept
#print axioms IpSettingStep.timeout_kept

end StackGlue.Poll
