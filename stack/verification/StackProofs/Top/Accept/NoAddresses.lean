import StackProofs.Top.Accept.AddressesRefused
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # `noAddresses` for one call of a program

Link holds the device MTU of the settings at every state a program reaches, so `addressesRefused` says the
clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
  {call : PublicCall p before after} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {items : List UdpItem}
  {g : Program} {r : Records} {step : Step}

theorem CallRan.noAddresses (c : CallRan o s n call m next seen entries calls items g r step) :
    ∀ asked, step.call = .addresses asked false →
      4 < (askedOf asked true).length ∨ 4 < (askedOf asked false).length ∨
        (s.mtu.val < 1280 ∧ askedOf asked true ≠ []) ∨ ∃ c ∈ asked, NotForHosts asked c :=
  addressesRefused call
    (congrArg (·.val) (c.stood.with_.reached.link_device_mtu.trans c.stood.settings.model.mtu.symm)) c.ran.shown

#print axioms CallRan.noAddresses

end StackAccept
