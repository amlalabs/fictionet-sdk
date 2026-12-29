import StackProofs.Effect.Iface.Addresses
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.GivenAsked
import StackProofs.Top.Glue.PollNativeConfigureRefusedAddresses
import StackProofs.Top.Glue.PollNativeGivenSetters

/-! # `noAddresses` for one public call

`SettingsAsked.noAddresses`: a list of addresses is refused only when it has more than four of a family,
an IPv6 address on a link under 1280 octets, or an address no host may hold.

`addressesRefused` says the clause for one public call of a state where Link's device MTU is the one of
the settings; `CallRan.noAddresses` says it for each call of a program. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The clause `noAddresses` of `SettingsAsked`, word for word. -/
def AddressesRefused (s : Settings) (step : Step) : Prop :=
  ∀ asked, step.call = .addresses asked false →
    4 < (askedOf asked true).length ∨ 4 < (askedOf asked false).length ∨
      (s.mtu.val < 1280 ∧ askedOf asked true ≠ []) ∨ ∃ c ∈ asked, NotForHosts asked c

/-- It is the one of the text. -/
theorem _root_.StackAccept.SettingsAsked.addressesRefused {s : Settings} {g : Program} {r more : Records}
    {step : Step} (asked : SettingsAsked s g r step more) : AddressesRefused s step := asked.noAddresses

/-- **The clause for one public call**, where Link's device MTU is the one of the settings. -/
theorem addressesRefused {s : Settings} {before after : p.State} (call : PublicCall p before after)
    (mtu : before.ifaceState.stack.link.device_mtu.val = s.mtu.val) {step : Step} (shown : StepOf call step) :
    AddressesRefused s step := by
  intro asked said
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.addresses.injEq, reduceCtorEq] at said
  rename_i cidrs answer next _ ran
  obtain ⟨rfl, rfl⟩ := said
  have lengths := askedOf_lengths cidrs.val
  obtain ⟨_, gives, -⟩ := StackEffect.set_ip_addrs_ran ran
  rcases set_ip_addrs_made gives with
    ⟨refused, -, -⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, listed, split, -, -, ⟨-, no, -⟩ | ⟨-, configured⟩, -⟩
  · rcases refused with none | ⟨addrs, v4, n4, v6, n6, listed, split, past⟩
    · have long : 8 < cidrs.val.length := by
        rcases Nat.lt_or_ge 8 cidrs.length with long | short
        · exact long
        · obtain ⟨_, taken, -⟩ := (IpGiven.given_addrs_of_spec cidrs).2 short
          cases Library.ok_inj (none.symm.trans taken)
      rcases Nat.lt_or_ge 4 (askedOf cidrs.val true).length with many | few
      · exact .inl many
      · exact .inr (.inl (by omega))
    · obtain ⟨count4, count6⟩ := split_lengths split
      rw [given_list listed] at count4 count6
      rcases past with many | many | ⟨some, narrow⟩
      · exact .inr (.inl (by omega))
      · exact .inl (by omega)
      · refine .inr (.inr (.inl ⟨by omega, fun empty => ?_⟩))
        rw [empty, List.length_nil] at count6
        omega
  · cases no
  · obtain ⟨stack, configured, -⟩ := StackEffect.iface_configure_context configured
    have configured : Stack.configure p.link.mem p.ip.mem before.ifaceState.stack v4 n4 v6 n6 routing = ok (false, stack) := configured
    obtain ⟨four, six⟩ := split_takes split
    have taken := given_list listed
    rcases native_configure_refused configured with ⟨c, inside, no⟩ | ⟨c, inside, no⟩
    · rw [four, taken] at inside no
      exact .inr (.inr (.inr (notForHosts_of4 inside no)))
    · rw [six, taken] at inside
      exact .inr (.inr (.inr (notForHosts_of6 inside no)))

#print axioms addressesRefused

end StackAcceptJoin
