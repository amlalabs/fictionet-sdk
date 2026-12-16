import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollNativeRoute6OperativeHeader

/-! Exact terminal header observations on the unified native relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An untimed terminal header event records the native request and response
without changing the reached state. -/
theorem IpNativeUnifiedAt.record_header_never
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (rq : IpSend U32 Unit) (why : SendRefusal) (now : U64) (e : IpEvolvedEv)
    (step : let sh := { st with q := withShadowQSix st.q s.host.six e6 }
      IpNativeEvolvedStep c₀ g4 g6 sh e sh)
    (six : e.PreservesSix) (below : ipEvolvedBelow c₀ e = [])
    (above : ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)])
    (up : ipEvolvedUp c₀ e = [.refused (sendRefusalOf why)]) (down : ipEvolvedDown c₀ e = [])
    (untimed : ipEvolvedTime c₀ e = none) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  let ev : IpNativeRoutedEv := .evolved e
  let sh := { st with q := withShadowQSix st.q s.host.six e6 }
  let xs : List IpEv := [.above (.request rq), .up (.never why)]
  have localRun : Machines.Rfc.Runs (· = sh) (IpNativeRoutedStep c₀ g4 g6) [ev] sh := by
    have initial : Machines.Rfc.Runs (· = sh) (IpNativeRoutedStep c₀ g4 g6) [] sh := .nil rfl
    exact .snoc initial step
  have timed : r.At (r.clock l now) [ev] := by
    intro event member t time
    rw [List.mem_singleton.mp member, show r.time ev = none from untimed] at time
    cases time
  have reached := atSt.of_routed_shadow_suffix (xs := xs) localRun
    (fun _ member => by obtain rfl := List.mem_singleton.mp member; exact six)
    atSt.inv.shadowRouted rfl rfl rfl rfl atSt.v6_entries
    (by rw [IpLayerTop.latest_append, latest_singleton_none r ev untimed, Nat.max_zero]; exact atSt.now_eq)
    atSt.aged
    (by rw [List.flatMap_singleton, show ipNativeRoutedBelow c₀ ev = [] from below]; rfl)
    (by rw [List.flatMap_singleton, show ipNativeRoutedAbove c₀ ev = _ from above]; rfl)
    (by rw [List.flatMap_singleton, show ipNativeRoutedUp c₀ ev = _ from up]
        exact .cons (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq]) .nil)
    (by rw [List.flatMap_singleton, show ipNativeRoutedDown c₀ ev = _ from down]; exact .nil)
  exact ⟨[ev], ⟨c, e4, e6, r4, r6, _, reached⟩, timed,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k a member _ => atSt.inv.shadowRouted.sound k a member)
      reached.runsInit atSt.inv.shadowRouted.heldNone
      (fun frame member => by rw [← atSt.mtu_eq_base]; exact atSt.inv.shadowRouted.owedWire frame member) timed⟩

private theorem header_never_v6_event
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {shadow : IpEvolvedState}
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 16#usize}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s shadow.q)
    (host : shadow.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6)
    (rows : shadow.routes6 = r6) (aged : shadow.q.aged = s.host.now.val)
    (fresh : Last6Fresh r6 s) (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why)) :
    ∃ e : IpEvolvedEv, IpNativeEvolvedStep c₀ g4 g6 shadow e shadow ∧ e.PreservesSix ∧
      ipEvolvedBelow c₀ e = [] ∧
      ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)] ∧
      ipEvolvedUp c₀ e = [.refused (sendRefusalOf why)] ∧
      ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = none := by
  let sClear : StackDriven.IpState R MB :=
    { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }
  have headerClear : Host.header_for (ipMem R MB) sClear.host rq = ok (.Never why) :=
    (header_for_v6_eq_cleared s rq da destination).trans header
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 inv.toEvolvedV6Only fresh aged destination
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans headerClear)
  have hv6 (pay : List UInt8) : (sendOf rq pay).ipv6 = true := by
    simp [sendOf, RfcFormIpReading.ipSendOf, destination]
  cases why with
  | Arguments =>
    have refused := post.never .Arguments rfl
    simp only [ConfiguredHeaderRefusal, destination] at refused
    rcases refused with ⟨_, invalid⟩ | ⟨bad, _⟩ | ⟨_, bad, _⟩
    · refine ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments), ?_, (by simp [IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]), rfl, rfl, rfl, rfl, rfl⟩
      have hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices shadow.q
          (.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments) shadow.q := by
        apply Whole.StepSend6RefusedFacts.step
        refine ⟨fun pay hpay => ?_, rfl⟩
        exact ⟨hv6 pay, (fun bad => by cases bad),
          Or.inr ⟨rfl, Or.inl ⟨rfl, invalid pay hpay⟩⟩,
          (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)), (fun _ _ _ bad => by cases bad)⟩
      exact ⟨shadow.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
        change Whole.Step (shadow.hostConfig c₀ g4 g6) ipChoices shadow.q _ shadow.q
        rwa [host]), rfl⟩
    · cases bad
    · cases bad
  | NoRoute =>
    have refused := post.never .NoRoute rfl
    simp only [ConfiguredHeaderRefusal, destination] at refused
    rcases refused with ⟨bad, _⟩ | ⟨_, hConf⟩ | ⟨_, bad, _⟩
    · cases bad
    · set dst128 := core.num.U128.from_be_bytes da
      have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
          ⟨true, RfcFormIpReading.ipAddrOf rq.source, natBytes 16 dst128.val, rq.tos.val⟩ := by
        simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, destination,
          RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire]
      have hno := ipNative_no_firstHop6_of_configuredHop6_none (e4 := e4) (g4 := g4) (g6 := g6)
        (src := RfcFormIpReading.ipAddrOf rq.source) (tos := rq.tos.val) inv.toEvolvedV6Only.paths hConf
      refine ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute), ?_, (by simp [IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]), rfl, rfl, rfl, rfl, rfl⟩
      have hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices shadow.q
          (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute) shadow.q := by
        apply Whole.StepSend6RefusedFacts.step
        refine ⟨fun pay _ => ?_, rfl⟩
        exact ⟨hv6 pay, (fun bad => by cases bad),
          Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, fun ⟨nh, hfh⟩ => by
            rw [RfcFormIpReading.ipRequestOf_send, hkey, Whole.firstHop_cfg6] at hfh
            exact hno ⟨nh, (firstHop_v6_filter_iff rfl).mpr hfh⟩⟩)⟩,
          (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
          (fun _ _ _ bad => by cases bad)⟩
      exact ⟨shadow.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
        change Whole.Step (shadow.hostConfig c₀ g4 g6) ipChoices shadow.q _ shadow.q
        rwa [host]), rfl⟩
    · cases bad
  | TooLarge most6 =>
    have refused := post.never (.TooLarge most6) rfl
    simp only [ConfiguredHeaderRefusal, destination] at refused
    rcases refused with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨most6', heq, hgt, sa, nh, hsrc_eq, hConf, hcap⟩
    · cases bad
    · cases bad
    · injection heq with heq
      subst heq
      have hbuilt := ipNative_header_tooLarge_v6_built inv.toEvolvedV6Only destination hsrc_eq hgt hcap headerClear
      set dst128 := core.num.U128.from_be_bytes da
      have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
          ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩ := by
        simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, destination,
          RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire]

      rcases ipNative_firstHop6_of_configuredHop6_some (e4 := e4) (g4 := g4) (g6 := g6)
          (src := wire sa.val) (tos := rq.tos.val) inv.toEvolvedV6Only.paths hConf with
          ⟨hop, hfh⟩ | ⟨gw, hlpm, hfh⟩
      · have hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices shadow.q
            (.send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge) shadow.q := by
          apply Whole.StepSend6RefusedFacts.step
          refine ⟨fun pay hpay => ?_, rfl⟩
          exact ⟨hv6 pay, (fun bad => by cases bad),
            Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hbuilt pay hpay,
              ⟨hop, by rw [RfcFormIpReading.ipRequestOf_send, hkey, Whole.firstHop_cfg6]; exact (firstHop_v6_filter_iff rfl).mp hfh⟩⟩))⟩,
            (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
            (fun _ _ _ bad => by cases bad)⟩
        exact ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge),
          ⟨shadow.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
            change Whole.Step (shadow.hostConfig c₀ g4 g6) ipChoices shadow.q _ shadow.q
            rw [host]
            exact hStep), rfl⟩,
          (by simp [IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]), rfl, rfl, rfl, rfl, rfl⟩
      · have hStep : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gw))
            ipChoices shadow.q (.send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge) shadow.q := by
          apply Whole.StepSend6RefusedFacts.step
          refine ⟨fun pay hpay => ?_, rfl⟩
          exact ⟨hv6 pay, (fun bad => by cases bad),
            Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hbuilt pay hpay,
              ⟨natBytes 16 gw.val, by rw [RfcFormIpReading.ipRequestOf_send, hkey, Whole.firstHop_cfg6]; exact (firstHop_v6_filter_iff rfl).mp hfh⟩⟩))⟩,
            (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
            (fun _ _ _ bad => by cases bad)⟩
        let e : Whole.Ev := .send6Refused (RfcFormIpReading.ipRequestOf rq) .tooLarge
        refine ⟨.routed e shadow.q.aged none (some gw), ?_, (by simp [IpEvolvedEv.PreservesSix]), rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨by simp [e, Whole.Ev.Reconfig], Or.inl rfl, (fun _ h => nomatch h), ?_,
          shadow.q, by rwa [host], rfl⟩
        intro router chosen
        obtain rfl := Option.some.inj chosen
        exact ⟨dst128.bv, by rw [rows, aged]; exact hlpm⟩
  | LocalNetwork =>
    exact False.elim ((ipNative_header_never_variant_cases post).2.1 rfl)
  | AddressUnreachable6 =>
    exact False.elim ((ipNative_header_never_variant_cases post).2.2 rfl)


theorem IpNativeUnifiedAt.header_never_v6
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 16#usize}
    (fresh : Last6Fresh r6 s) (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why)) (now : U64) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  let sh := { st with q := withShadowQSix st.q s.host.six e6 }
  have host : sh.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    change (hostsOfConfig c₀ st.gateway4 st.addrs4 g4 g6 sh.q.six).now sh.q.six = _
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six
  have shadow : Host.header_for (ipMem R MB) (withShadowSix s e6).host rq = ok (.Never why) := by
    change Host.header_for (ipMem R MB) (withSixLimHost s.host _ _) rq = ok (.Never why)
    rwa [host_header_for_sixLim]
  obtain ⟨ev, step, six, below, above, up, down, untimed⟩ :=
    header_never_v6_event (shadow := sh) atSt.inv.shadowRouted host atSt.routes6Eq atSt.aged fresh destination shadow
  exact atSt.record_header_never rq why now ev step six below above up down untimed

#print axioms IpNativeUnifiedAt.header_never_v6

end StackGlue.Poll
