import StackProofs.Acceptance.WrongUnsent
import StackProofs.Acceptance.WrongGateway
import StackProofs.Acceptance.WrongRoutes
import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Effect.Iface.Asked

/-! # Answers to the program that the theorems on them refuse

Each example applies a theorem of `WrongUnsent`, `WrongGateway` or `WrongRoutes` to concrete answers, so its premises hold
together. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.Met

open HeldBack (settings)
open WrongRoutes (route far router default4 default4_leads)

private def socket : sockets.UdpHandle := ⟨1#u64, 0#u32⟩
private def program : Program := { limit := 1500#usize, now := 0, port := fun _ => some (0#usize, 53#u16) }
private def step : Step :=
  { call := .other, now := 0, read := [], wrote := [], refused := [], addressing := StackEffect.noAddressing }

/-- UDP dropped a datagram of the socket, for its source. -/
private def dropped : List UdpItem := [.ordinary (.up (.record (.Unsent 0#usize .SourceNotLocal far)))]

example {o now clock denied sends calls g' tcpNow} : ¬ TellsUdp settings now StackEffect.noAddressing clock denied sends calls
    (program.after o settings step {} { udpLog := dropped } tcpNow) g' (.udpError socket (.Ok none)) :=
  silent_unsent_refuted rfl rfl

/-- UDP says that it dropped one of another socket, or one for its length. -/
example {d : Datagram} {why outcome} : ¬ Finishes { d with slot := 0#usize } outcome (.up (.record (.Unsent 1#usize why far))) :=
  other_datagram_unsent_refuted (.inl (show 1#usize ≠ 0#usize by decide))

example {d outcome} : ¬ Finishes d outcome (.up (.record (.Unsent 0#usize .DoesNotFit far))) :=
  other_reason_unsent_refuted nofun

example {ended} : ¬ DatagramsRead [.ordinary (.up (.record (.Unsent 0#usize .DoesNotFit far)))] ended :=
  other_reason_refuted (why := .DoesNotFit) nofun (List.mem_singleton_self _)

/-- The program gives one route, by 192.0.2.7, and it is refused. -/
example {g r more} : ¬ SettingsAsked settings g r { step with call := .routes [default4 7#u8] false } more :=
  refused_router_refuted rfl (by unfold NotForRouters; decide +kernel)

example : ¬ ByTheList [default4 7#u8, default4 8#u8] False 0 far (some (valueOf (router 8#u8))) :=
  WrongRoutes.second_refuted (default4_leads) rfl (by decide)

end StackAccept.Met
