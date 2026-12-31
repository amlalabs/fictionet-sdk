import IpLayer.Top.HeaderMost
import IpLayer.Top.Inside.RefusedSend
import IpLayer.Top.Routed.InsideRefused
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsV6
import StackProofs.Top.Glue.PollNativeSendInside4
import StackProofs.Top.Glue.PollNativeSendInside6

/-! # A datagram to the host itself that IP refuses goes on IP's record

`header_inside` refused it for its addresses or for its length. The event has the time of the call and changes nothing, IP's clock
included. What the refusal read is the same at both times: the settings, and the addresses taken in under
`any_ip`, which hang on a clock only when there are routes; then IP's clock is that of the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {now : U64}
  {was : StackAccept.Turning} {rq : IpSend U32 Unit} {but : List UInt8 → Prop} {why : fictionet_interface_datagrams.SendRefusal}

private theorem IpNativeUnifiedAt.refused_step4 {da : Array U8 4#usize}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (behind : s.host.now.val ≤ now.val)
    (settled : HasRoutes s → s.host.now = now) (destination : rq.destination = .V4 da)
    (header : Ip.header_inside (ipMem im) s rq = ok (.Never why))
    (self : st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.destination)) :
    ∃ taken, IpNativeRoutedStep c₀ st
      (.inHost now.val (.send4Refused now.val 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) taken) st := by
  have at_ := atSt.routedAt
  have aged := atSt.aged.le.trans behind
  have then_ := atSt.toSelf_at atSt rfl settled self
  rcases header_inside_never header with rfl | ⟨named, rfl⟩
  · refine ⟨{}, inHost_refused4 aged ⟨nofun, nofun, nofun⟩ then_ fun payload length => .inl ⟨rfl, ?_⟩⟩
    rw [hostConfigTaking_none]
    have defined := at_.self_defined4 (d := core.num.U32.from_be_bytes da) (by
      rw [u32_from_be_bytes_wire]; rwa [destination] at self)
    rcases at_.inv.header_inside_arguments (fun d four => by cases destination.symm.trans four; exact defined) header with
      refused | foreign
    · obtain ⟨_, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged destination
      obtain rfl := Library.ok_inj (post.header_eq.symm.trans refused)
      have no := post.never .Arguments rfl
      simp only [NativeHeaderRefusal, destination] at no
      rcases no with ⟨-, none_⟩ | ⟨no, -⟩ | ⟨_, no, -⟩
      · rw [atSt.hostConfig_eq]; exact none_ payload length _
      · cases no
      · cases no
    · obtain ⟨_, ran, same⟩ := at_.takes_itself rq.source
      cases Library.ok_inj (ran.symm.trans foreign)
      exact at_.unbuilt_inside4 destination self (fun own => nomatch same.mpr (ipAddrOf_eq _ ▸ own)) payload _
  · obtain ⟨may, most, value, sized⟩ := atSt.inv.header_inside4 destination header (by simp)
    obtain ⟨sa, source, ttl, from_, zero, loopback⟩ := atSt.inv.maySend4_at settled may
    refine ⟨senderOf c e4 e6 r4 r6 now rq, inHost_refused4 aged (senderOf_taking (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq
      atSt.routes6Eq atSt.inv.six.held atSt.hostConfig_eq) then_ fun payload length => .inr ⟨rfl, ?_, ?_⟩⟩
    · rintro ⟨dg, built, fits⟩
      rw [atSt.hostConfig_eq] at built fits
      have total := built4_length built
      rw [show (RfcFormIpReading.ipRequestOf rq |>.send payload).payload.length = rq.payload.val from length] at total
      exact absurd sized.over.2 (by omega)
    · rw [atSt.hostConfig_eq]
      exact from_.built_or_long atSt.inv.cfgOk source destination ttl zero loopback false payload

private theorem IpNativeUnifiedAt.refused_step6 {da : Array U8 16#usize}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (behind : s.host.now.val ≤ now.val)
    (settled : HasRoutes s → s.host.now = now) (destination : rq.destination = .V6 da)
    (header : Ip.header_inside (ipMem im) s rq = ok (.Never why))
    (self : st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.destination)) :
    ∃ taken, IpNativeRoutedStep c₀ st
      (.inHost now.val (.send6Refused (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) taken) st := by
  have at_ := atSt.routedAt
  have aged := atSt.aged.le.trans behind
  have then_ := atSt.toSelf_at atSt rfl settled self
  have six : (RfcFormIpReading.ipRequestOf rq).ipv6 = true := by simp [RfcFormIpReading.ipRequestOf, destination]
  rcases header_inside_never header with rfl | ⟨named, rfl⟩
  · refine ⟨{}, inHost_refused6 aged ⟨nofun, nofun, nofun⟩ then_ six fun payload length => .inl ⟨rfl, ?_⟩⟩
    rw [hostConfigTaking_none]
    rcases at_.inv.header_inside_arguments (fun d four => by cases destination.symm.trans four) header with refused | foreign
    · obtain ⟨_, post⟩ := ipNativeEvolvedInv_header_v6 atSt.inv atSt.aged destination
      obtain rfl := Library.ok_inj (post.header_eq.symm.trans refused)
      have no := post.never .Arguments rfl
      simp only [NativeHeaderRefusal, destination] at no
      rcases no with ⟨-, none_⟩ | ⟨no, -⟩ | ⟨_, no, -⟩
      · rw [atSt.hostConfig_eq]; exact none_ payload length
      · cases no
      · cases no
    · obtain ⟨_, ran, same⟩ := at_.takes_itself rq.source
      cases Library.ok_inj (ran.symm.trans foreign)
      exact at_.unbuilt_inside6 destination self (fun own => nomatch same.mpr (ipAddrOf_eq _ ▸ own)) payload
  · obtain ⟨may, most, value, sized⟩ := atSt.inv.header_inside6 destination header (by simp) (by simp)
    obtain ⟨sa, args⟩ := atSt.inv.maySend6_at settled may
    refine ⟨senderOf c e4 e6 r4 r6 now rq, inHost_refused6 aged (senderOf_taking (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq
      atSt.routes6Eq atSt.inv.six.held atSt.hostConfig_eq) then_ six fun payload length => .inr ⟨rfl, ?_⟩⟩
    rw [atSt.hostConfig_eq]
    exact args.too_long (fun _ => by have := sized.over.2; omega) payload length

/-- IP names what the host receives. -/
private theorem IpNativeUnifiedAt.names_most_inside {most : U32} {now : Nat} {ev : Whole.Ev} {taken : TakenAddress}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (header : Ip.header_inside (ipMem im) s rq = ok (.Never (.TooLarge most)))
    (above : ipNativeRoutedAbove c₀ (.inHost now ev taken) = [.request (RfcFormIpReading.ipRequestOf rq)]) :
    NamesMost c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l (.inHost now ev taken) most := by
  intro req asked _ covered
  cases above.symm.trans asked
  refine ⟨st, (atSt.control.reasons covered).control, ?_⟩
  change _ = StackAccept.hostTakes c₀ st _
  unfold StackAccept.hostTakes
  rw [atSt.hostConfig_eq]
  cases destination : rq.destination with
  | V4 =>
    obtain ⟨-, _, value, sized⟩ := atSt.inv.header_inside4 destination header (by simp)
    simpa [RfcFormIpReading.ipRequestOf, destination, sized.over.1] using value
  | V6 =>
    obtain ⟨-, _, value, sized⟩ := atSt.inv.header_inside6 destination header (by simp) (by simp)
    simpa [RfcFormIpReading.ipRequestOf, destination, sized.over.1] using value

/-- **A datagram to the host itself that IP refuses** is one event of the record, at the time of the call. -/
theorem IpNativeUnifiedAt.refuses_inside
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (free : ∀ now f rest, was ≠ .sent now f rest)
    (within : callNow now = now) (ready : IpEgressClockReadyAt now s)
    (header : Ip.header_inside (ipMem im) s rq = ok (.Never why))
    (self : st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.destination)) :
    ∃ ev taken, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [.inHost now.val ev taken])
        (h ++ [.above (.request rq), .up (.never why)]) st .none but ∧
      OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l [.inHost now.val ev taken] now.val now.val := by
  have there : callTime now = now.val := (callNow_val now).symm.trans (congrArg _ within)
  have behind := ready.ceiling.trans there.le
  have settled := fun routes => UScalar.eq_of_val_eq ((ready.settled routes).trans there)
  obtain ⟨ev, taken, is, step⟩ : ∃ ev taken,
      (ev = .send4Refused now.val 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why) ∨
        ev = .send6Refused (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) ∧
      IpNativeRoutedStep c₀ st (.inHost now.val ev taken) st := by
    cases destination : rq.destination with
    | V4 da =>
      obtain ⟨taken, step⟩ := atSt.refused_step4 behind settled destination header self
      exact ⟨_, taken, .inl rfl, step⟩
    | V6 da =>
      obtain ⟨taken, step⟩ := atSt.refused_step6 behind settled destination header self
      exact ⟨_, taken, .inr rfl, step⟩
  have hops (plain : ∀ e ∈ l ++ [.inHost now.val ev taken], TakesNoRedirect c₀ e) :=
    (atSt.defaultHops fun e inside => plain e (List.mem_append_left _ inside)).hops.left (more := [.inHost now.val ev taken]) .of_q
      fun _ inside _ => inside
  have record : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [.inHost now.val ev taken])
      (h ++ [.above (.request rq), .up (.never why)]) { st with q := st.q } .none but := by
    rcases is with rfl | rfl
    all_goals
      exact atSt.of_routed_suffix
        (atSt.control.crossed.next (.refused free rfl rfl) (by rintro - ⟨_, _, no⟩; cases no)) atSt.control.own.still
        (.one step (.still rfl)) hops atSt.inv (.refl _) rfl rfl rfl atSt.v6_entries
        (by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]; exact atSt.now_eq) atSt.aged rfl rfl
        (.cons (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq]) .nil) .nil rfl
        (.inr (.snoc (log := []) (.nil rfl) (judgedStep_plain step (by rintro _ ⟨⟩; rfl))))
        (·.refuse atSt.kept.up rfl (by simp) nofun fun _ is_ => atSt.names_most_inside (is_ ▸ header) rfl)
  exact ⟨ev, taken, record, ipOwnClock_onTime.1 (ipNativeRouted_onTime_of_runs atSt.floor atSt.runsInit
    (fun k r member _ => atSt.inv.sound k r member) record.runs atSt.inv.heldNone (atSt.inv.owedFits atSt.mtu_eq_base) atSt.reportsGo at_inHost)⟩

/-- The size that such a refusal names is less than the datagram has, and no less than the floor of a path. -/
theorem IpNativeUnifiedAt.refused_most {most : U32}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (header : Ip.header_inside (ipMem im) s rq = ok (.Never (.TooLarge most))) : OverMost c₀.mtu.val rq most := by
  unfold OverMost
  rw [← atSt.mtu_eq_base]
  have ⟨least4, least6⟩ := atSt.inv.routed.receives_floor
  cases destination : rq.destination with
  | V4 da =>
    obtain ⟨-, _, value, sized⟩ := atSt.inv.header_inside4 destination header (by simp)
    obtain ⟨rfl, over⟩ := sized.over
    exact ⟨over, value ▸ least4⟩
  | V6 da =>
    obtain ⟨-, _, value, sized⟩ := atSt.inv.header_inside6 destination header (by simp) (by simp)
    obtain ⟨rfl, over⟩ := sized.over
    exact ⟨over, value ▸ least6⟩

#print axioms IpNativeUnifiedAt.refuses_inside
#print axioms IpNativeUnifiedAt.refused_most

end StackGlue.Poll
