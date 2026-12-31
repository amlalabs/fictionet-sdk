import IpLayer.Top.HeaderMost
import IpLayer.Top.Inside.RefusedSend
import IpLayer.Top.Routed.InsideRefused
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsV6
import StackProofs.Top.Glue.PollNativeSendInside4
import StackProofs.Top.Glue.PollNativeSendInside6

/-! # A datagram to the host itself that IP refuses goes on IP's record

`header_local` refused it for its addresses or for its length. The event has the time of the call and changes nothing, IP's clock
included. What the refusal read is the same at both times: the settings, the path estimates, and the addresses taken in under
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
    (header : Host.header_local (ipMem im) s.host rq = ok (.Never why))
    (self : st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.destination)) :
    ∃ taken, IpNativeRoutedStep c₀ st
      (.inHost now.val (.send4Refused now.val 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) taken) st := by
  have at_ := atSt.routedAt
  have aged := atSt.aged.le.trans behind
  have then_ := atSt.toSelf_at atSt rfl settled self
  rcases header_local_never header with rfl | ⟨named, rfl⟩
  · refine ⟨{}, inHost_refused4 aged ⟨nofun, nofun, nofun⟩ then_ fun payload length => .inl ⟨rfl, ?_⟩⟩
    rw [hostConfigTaking_none]
    have defined := at_.self_defined4 (d := core.num.U32.from_be_bytes da) (by
      rw [u32_from_be_bytes_wire]; rwa [destination] at self)
    rcases at_.inv.header_local_arguments (fun d four => by cases destination.symm.trans four; exact defined) header with
      refused | foreign
    · obtain ⟨_, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged destination
      obtain rfl := Library.ok_inj (post.header_eq.symm.trans refused)
      have no := post.never .Arguments rfl
      simp only [NativeHeaderRefusal, destination] at no
      rcases no with ⟨-, none_⟩ | ⟨no, -⟩ | ⟨_, no, -⟩
      · rw [atSt.hostConfig_eq]; exact none_ payload length
      · cases no
      · cases no
    · obtain ⟨_, ran, same⟩ := at_.takes_itself rq.source
      cases Library.ok_inj (ran.symm.trans foreign)
      exact at_.unbuilt_inside4 destination self (fun own => nomatch same.mpr (ipAddrOf_eq _ ▸ own)) payload _
  · obtain ⟨most, may, sized⟩ := atSt.inv.header_local4 destination header (by simp)
    obtain ⟨_, -, later⟩ := atSt.inv.maySend4_at behind settled may
    obtain ⟨sa, source, ttl, from_, ⟨zero, loopback⟩, -⟩ := later
    obtain ⟨_, _, _, _, _, limit⟩ := may
    obtain ⟨_, again, value⟩ := at_.inv.payload_limit4 atSt.aged (destination := core.num.U32.from_be_bytes da)
    cases Library.ok_inj (again.symm.trans limit)
    refine ⟨senderOf c e4 e6 r4 r6 now rq, inHost_refused4 aged (senderOf_taking (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq
      atSt.routes6Eq atSt.inv.six.held atSt.hostConfig_eq) then_ fun payload length => .inr ⟨rfl, ?_, ?_⟩⟩
    · rintro ⟨dg, built, fits⟩
      rw [atSt.hostConfig_eq] at built fits
      exact absurd fits (ipNative_built4_over destination sized.over.2 value.symm length built).not_ge
    · rw [atSt.hostConfig_eq]
      exact from_.built_or_long atSt.inv.cfgOk source destination ttl zero loopback _ payload

private theorem IpNativeUnifiedAt.refused_step6 {da : Array U8 16#usize}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (behind : s.host.now.val ≤ now.val)
    (settled : HasRoutes s → s.host.now = now) (destination : rq.destination = .V6 da)
    (header : Host.header_local (ipMem im) s.host rq = ok (.Never why))
    (self : st.ToSelf c₀ s.host.now.val (RfcFormIpReading.ipAddrOf rq.destination)) :
    ∃ taken, IpNativeRoutedStep c₀ st
      (.inHost now.val (.send6Refused (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)) taken) st := by
  have at_ := atSt.routedAt
  have aged := atSt.aged.le.trans behind
  have then_ := atSt.toSelf_at atSt rfl settled self
  have six : (RfcFormIpReading.ipRequestOf rq).ipv6 = true := by simp [RfcFormIpReading.ipRequestOf, destination]
  rcases header_local_never header with rfl | ⟨named, rfl⟩
  · refine ⟨{}, inHost_refused6 aged ⟨nofun, nofun, nofun⟩ then_ six fun payload length => .inl ⟨rfl, ?_⟩⟩
    rw [hostConfigTaking_none]
    rcases at_.inv.header_local_arguments (fun d four => by cases destination.symm.trans four) header with refused | foreign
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
  · obtain ⟨most, may, sized⟩ := atSt.inv.header_local6 destination header (by simp) (by simp)
    obtain ⟨_, -, sa, args, -⟩ := atSt.inv.maySend6_at behind settled may
    obtain ⟨_, _, limit⟩ := may
    obtain ⟨_, again, value⟩ := atSt.inv.payload_max6_at s.host.now (fun _ => atSt.aged) (core.num.U128.from_be_bytes da)
      (wire sa.val) rq.tos.val
    cases Library.ok_inj (again.symm.trans limit)
    refine ⟨senderOf c e4 e6 r4 r6 now rq, inHost_refused6 aged (senderOf_taking (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq
      atSt.routes6Eq atSt.inv.six.held atSt.hostConfig_eq) then_ six fun payload length => .inr ⟨rfl, ?_⟩⟩
    rw [atSt.hostConfig_eq]
    exact args.too_long sized.over.2 value payload length

/-- **A datagram to the host itself that IP refuses** is one event of the record, at the time of the call. -/
theorem IpNativeUnifiedAt.refuses_inside
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (free : ∀ now f rest, was ≠ .sent now f rest)
    (within : callNow now = now) (ready : IpEgressClockReadyAt now s)
    (header : Host.header_local (ipMem im) s.host rq = ok (.Never why))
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
  exact ⟨ev, taken, record, ipOwnClock_onTime.1 (ipNativeRouted_onTime_of_runs atSt.floor atSt.runsInit
    (fun k r member _ => atSt.inv.sound k r member) record.runs atSt.inv.heldNone (atSt.inv.owedFits atSt.mtu_eq_base) atSt.reportsGo at_inHost)⟩

/-- The size that such a refusal names is less than the datagram has, and no less than the floor of a path. -/
theorem IpNativeUnifiedAt.refused_most {most : U32}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (header : Host.header_local (ipMem im) s.host rq = ok (.Never (.TooLarge most))) : OverMost c₀.mtu.val rq most := by
  unfold OverMost
  rw [← atSt.mtu_eq_base]
  cases destination : rq.destination with
  | V4 da =>
    obtain ⟨_, ⟨_, _, _, _, _, limit⟩, sized⟩ := atSt.inv.header_local4 destination header (by simp)
    obtain ⟨rfl, over⟩ := sized.over
    obtain ⟨_, again, value⟩ := atSt.inv.routed.payload_limit4 atSt.aged (destination := core.num.U32.from_be_bytes da)
    cases Library.ok_inj (again.symm.trans limit)
    exact ⟨over, value ▸ (atSt.mtu_eq_base ▸ ipNativeRoutedRuns_floor4 atSt.runsInit : KeepsFloor4 c.mtu.val _).limit⟩
  | V6 da =>
    obtain ⟨_, ⟨_, _, limit⟩, sized⟩ := atSt.inv.header_local6 destination header (by simp) (by simp)
    obtain ⟨rfl, over⟩ := sized.over
    exact ⟨over, (atSt.inv.routed.payload_floor6 atSt.aged).2 limit⟩

#print axioms IpNativeUnifiedAt.refuses_inside
#print axioms IpNativeUnifiedAt.refused_most

end StackGlue.Poll
