import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.SettingReadsRun
import StackProofs.Top.Glue.PollPublicAddressesHeld
import StackProofs.Top.Accept.GroupsJoined
import StackProofs.Top.Accept.AddressesShown

/-! # The settings stand between two calls

`SettingsStand s state m g` is what the clauses on settings read of the state before a call: the model
`m` has the settings `s` (`HoldsSettings`), the ledger `g` has what the native state holds
(`SettingsHeld`, `AddressesHeld`, `GroupsSound`, `AddrsHeld`), and IP has the MTU of the settings. It
holds of a made network (`SettingsStand.start`), one call keeps it (`SettingsStand.step`), and it does
not read the device (`SettingsStand.on`, `SettingsStand.back`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings}

/-- The settings, as the model, the native state and the ledger hold them. -/
structure SettingsStand (s : Settings) (state : p.State) (m : PublicModel p) (g : Program) : Prop where
  model : HoldsSettings s m
  held : SettingsHeld state g
  addresses : AddressesHeld state.ifaceState.cx
  groups : GroupsSound state.ifaceState.stack.ip g.groups
  addrs : AddrsHeld state.ifaceState.cx g
  ipMtu : s.ip.mtu.val = s.mtu.val

/-- They stand in a made network, at the ledger of `Replay.nil`. -/
theorem SettingsStand.start {initial : p.State} (start : PublicNetStart p initial)
    (run : MadeAsRun codeOffsets start s) {m : PublicModel p} (made : p.InitialModel start m)
    (reached : PublicReached p initial m) :
    SettingsStand s initial m { limit := s.receiveLimit, now := s.started } where
  model := .of_start run made
  held := SettingsHeld.start run.asked made reached
  addresses := AddressesHeld.start start
  groups := GroupsSound.start made reached
  addrs := AddrsHeld.start start rfl
  ipMtu := run.asked.ipMtu

/-- One call keeps them. -/
theorem SettingsStand.step {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {o : Offsets} {r more : Records} {g told : Program} {step : Step}
    {tcpNow : Nat} (stand : SettingsStand s before m g) (reached : PublicReached p before m)
    (follows : m.Follows seen next) (shown : StepOf call step) (tells : Tells o s r more g told step) :
    SettingsStand s after next (told.after o s step r more tcpNow) :=
  { stand with
    model := stand.model.follows follows
    held := SettingsHeld.step reached stand.held shown tells
    addresses := stand.addresses.step call
    groups := by
      show GroupsSound _ (groupsAfter told.groups step.call)
      rw [tells.groups, shown.said]
      exact GroupsSound.step reached stand.held.groups stand.groups
    addrs := stand.addrs.step stand.addresses shown }

variable {state : p.State} {m : PublicModel p} {g : Program}

/-- They do not read the device: they move to any device of any type. -/
theorem SettingsStand.on (stand : SettingsStand s state m g) {D : Type} (driver : device.Device D) (device : D) :
    SettingsStand (p := p.on driver) s ⟨state.ifaceState, device, state.sockets⟩ (modelOn m driver) g :=
  { stand with model := { stand.model with }, held := { stand.held with } }

/-- And back to the device type of the profile. -/
theorem SettingsStand.back {D : Type} {driver : device.Device D} {state : (p.on driver).State}
    {m : PublicModel (p.on driver)} (stand : SettingsStand s state m g) (device : p.D) :
    SettingsStand (p := p) s ⟨state.ifaceState, device, state.sockets⟩ (modelBack m) g :=
  { stand with model := { stand.model with }, held := { stand.held with } }

end StackAccept
