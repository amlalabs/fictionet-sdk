import IpLayer.Top.Runs.FinishWitness
import StackProofs.Acceptance.ControlFramesWrong
import StackProofs.Acceptance.WrongInsideSize
import StackProofs.Acceptance.WrongJumboFragment

/-! # Hosts that the theorems on IP's messages refuse

Each example applies a theorem of `ControlWrong`, `WrongInsideSize` or `WrongJumboFragment` to a host at rest, so its premises
hold together. -/

open Aeneas Aeneas.Std
open IpLayerHost IpLayerTop IpLayerTop.FinishWitness StackAcceptance.IpRuns
open FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept

variable {st : IpEvolvedState}

private theorem same_host : SameHost host host := ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

example {now} : ¬ Explained settings (errors4 []) host (.evolved (.normal (.handBack4 now toClosedPort .unicast .noPort []))) :=
  errorsInside_refuted rfl (List.forall_mem_nil _) same_host rfl

example {link} : ¬ IpBusy settings (· = host) [] (.input (.ipv4 echoRequest link)) :=
  ignored_refuted (List.forall_mem_nil _) ⟨_, .nil rfl, fun _ _ _ => nofun⟩ link

/-- A Redirect, as far as the theorem reads it. -/
private def redirect : List UInt8 := [0x45, 0, 0, 28, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 9, 10, 0, 0, 2, 5]

example {link} : ¬ IpBusy settings (· = host) [] (.input (.ipv4 redirect link)) :=
  redirect_left_refuted (by decide) link

/-- 1,000 octets for an address of the host itself. -/
private def inside : SendRequest where
  ipv6 := true
  source := List.replicate 16 1
  destination := List.replicate 16 1
  protocol := 17
  tos := 0
  hopLimit := none
  dfMode := .Do
  optionLength := 0
  length := 1000

example {now taken} : ¬ start.InsideStep settings now (.send6Refused inside .tooLarge) taken st :=
  WrongInside.link_sized_refuted rfl (WrongInside.short_fits (by decide +kernel) (by decide))

/-- 2001:db8::1. -/
private def one : List UInt8 := [0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

example : ¬ Reports { start with q := { start.q with six := ⟨[], [(one, 64)], none, none⟩ } }
    (.recv6 (fragmentJumbo (List.replicate 65536 0)) false .none) st :=
  jumbo_fragment_dropped_refuted (log := []) List.length_replicate rfl fun _ run => by
    rw [at_rest run, ToHost, show FictionetSpec.Ip.Host.destination6 (fragmentJumbo _) = one from rfl]
    decide +kernel

end StackAccept
