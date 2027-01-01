import StackProofs.Top.Glue.PollNativeArriveInside
import IpLayer.Top.Inside.RefusesInside

/-! # A datagram to the host itself that IP refuses goes on IP's record

`header_inside` refused it for its addresses or for its length. The event has the time of the call and changes nothing, IP's clock
included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpEffect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {now : U64}
  {was : StackAccept.Turning} {rq : IpSend U32 fictionet_interface_datagrams.Leading} {why : fictionet_interface_datagrams.SendRefusal}
  {but : List UInt8 → Prop}

/-- **A datagram to the host itself that IP refuses** is one event of the record, at the time of the call. A size that the refusal
names is less than the datagram has, and no less than the floor of a path. -/
theorem IpNativeUnifiedAt.refuses_inside
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st .none but)
    (within : callNow now = now) (ready : IpEgressClockReadyAt now s)
    (header : Ip.header_inside (ipMem im) s rq = ok (.Never why)) (self : st.ToSelf c₀ s.host.now.val (addrOf rq.destination)) :
    (∃ ev taken, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [.inHost now.val ev taken])
        (h ++ [.above (.request rq), .up (.never why)]) st .none but ∧
      OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l [.inHost now.val ev taken] now.val now.val) ∧
      ∀ most, why = .TooLarge most → OverMost c₀.mtu.val rq most := by
  have there : callTime now = now.val := (callNow_val now).symm.trans (congrArg _ within)
  obtain ⟨clock, settled⟩ := atSt.settles ready within
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨⟨taken, step⟩, names⟩ := here.refuses_inside now (clock ▸ settled) header
    (clock ▸ atSt.self_at (fun routes => (ready.settled routes).trans there) self)
  rw [clock] at step
  refine ⟨?_, fun most is => by have := (names most is).1; rwa [show c₀.mtu = c.mtu by rw [atSt.cfgBase]]⟩
  obtain ⟨ev, is, step⟩ : ∃ ev, (ev = .send6Refused (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why) ∨
      ev = .send4Refused now.val 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) ∧
      IpNativeRoutedStep c₀ st (.inHost now.val ev taken) st := by
    split at step
    exacts [⟨_, .inl rfl, step⟩, ⟨_, .inr rfl, step⟩]
  have asks : ipEvolvedAbove c₀ (.normal ev) = [.request (RfcFormIpReading.ipRequestOf rq)] := by rcases is with rfl | rfl <;> rfl
  have hops (plain : ∀ e ∈ l ++ [.inHost now.val ev taken], TakesNoRedirect c₀ e) :=
    (atSt.defaultHops fun e inside => plain e (List.mem_append_left _ inside)).hops.left (more := [.inHost now.val ev taken]) .of_q
      fun _ inside _ => inside
  have named {most} (is : why = .TooLarge most) :
      NamesMost c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l (.inHost now.val ev taken) most := by
    intro req asked _ covered
    cases asks.symm.trans asked
    refine ⟨st, (atSt.control.reasons covered).control, (names most is).2.trans ?_⟩
    change _ = StackAccept.hostTakes c₀ st _
    unfold StackAccept.hostTakes
    rw [atSt.hostConfig_eq]
  have record : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [.inHost now.val ev taken])
      (h ++ [.above (.request rq), .up (.never why)]) st .none but := by
    rcases is with rfl | rfl
    all_goals
      exact atSt.goes_on here here (.one step (.still rfl))
        { below := rfl, above := rfl, up := .cons (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq]) .nil, down := .nil }
        (atSt.untimed (latest_singleton_none _ _ rfl))
        (by rw [errorTimes4_append]; exact counted.trans (List.append_nil _).symm) (atSt.redirects_on here fun _ => id) hops
        (atSt.control.covered (atSt.control.crossed.next (.refused nofun rfl rfl) (by rintro - ⟨_, _, no⟩; cases no))
          atSt.control.own.still (.snoc (log := []) (.nil rfl) (judgedStep_plain step (by rintro _ ⟨⟩; rfl))))
        (atSt.passed.refuse atSt.kept.up rfl (by simp) nofun fun _ is => named is)
  exact ⟨ev, taken, record, ipOwnClock_onTime.1 (atSt.onTime record at_inHost)⟩

#print axioms IpNativeUnifiedAt.refuses_inside

end StackGlue.Poll
