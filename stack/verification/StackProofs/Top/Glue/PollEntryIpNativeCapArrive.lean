import StackProofs.Top.Glue.PollEntryIpNativeCapExpire
import IpLayer.Top.Addresses6Kept
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollEntryIpNativeCapArriveV4
import StackProofs.Top.Glue.PollEntryIpNativeCapPrepare
import StackProofs.Top.Glue.PollEntryIpNativeCapHeader
import StackProofs.Top.Glue.PollEntryIpNativeCapNotices
import StackProofs.Top.Glue.PollEntryLinkNoticeOff
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuPackets
import StackProofs.Top.Glue.PollNativeRouteFreeArrival

/-!
Full-range (`68..65535`) empty-route capacity-aware arrival and complete
`IpAdmittedClockSpec` over the unchanged `ipNativeEvolvedRfc`, carrying link
arrival evidence `some (linkSixNoticeMtuOk c₀.mtu)` with zero `SixFitBounds`,
zero low-MTU premise, and zero IP arrival premise.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerSix
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section CapArriveFullRange

variable {R MB : Usize}

/-- Below an MTU of 1280 the two relations differ only in this: that no IPv6 address is
reported unique. -/
theorem ipNativeEmptyRoutesCapRel_iff_of_lt_1280
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (hLt : c₀.mtu.val < 1280) :
    IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h ↔
      IpNativeEmptyRoutesRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h ∧
        assignedFrom s.host.six 0 = [] :=
  ⟨fun rel => ⟨rel.toEmptyRoutesRel, rel.2.2 hLt⟩,
    fun ⟨⟨⟨c, e4, e6, r4, r6, st, atSt⟩, hEmpty⟩, unassigned⟩ =>
      ⟨⟨c, e4, e6, r4, r6, st, atSt.toCap⟩, hEmpty, fun _ => unassigned⟩⟩

private theorem cap_empty_of_ge_1280
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (h1280 : 1280 ≤ c₀.mtu.val)
    (hRel : IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hEmpty : IpNativeEmptyRoutes s) :
    IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h :=
  ⟨hRel, hEmpty, fun hLt => absurd hLt (by omega)⟩

private theorem cap_heldThen_lift_empty
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {now : U64}
    (h1280 : 1280 ≤ c₀.mtu.val)
    (hEmpty : IpNativeEmptyRoutes s)
    (hHeld : HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpNativeCapEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now) :
    HeldThen (ipTakes R MB) (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀)
      RfcFormIpReading.ipBackUp (IpNativeEmptyRoutesCapRel c₀ e4₀ g4 g6 six₀ ctor) s l h now := by
  obtain ⟨⟨s0, es0, hRel0, hCap0, hAt0, hOn0⟩, u, hH, hSome⟩ := hHeld
  refine ⟨⟨s0, es0, hRel0,
      cap_empty_of_ge_1280 h1280 hCap0 (hEmpty.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel0))),
      hAt0, hOn0⟩,
    u, hH, fun x hx => ?_⟩
  obtain ⟨⟨s', es', hRel, hCap', hAt, hOn⟩, hRef⟩ := hSome x hx
  refine ⟨⟨s', es', hRel,
      cap_empty_of_ge_1280 h1280 hCap' (hEmpty.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel))),
      hAt, hOn⟩,
    fun why hbu => ?_⟩
  obtain ⟨tag, hRefTag, s2, es2, hRel2, hCap2, hAt2, hOn2⟩ := hRef why hbu
  exact ⟨tag, hRefTag, s2, es2, hRel2,
    cap_empty_of_ge_1280 h1280 hCap2 (hEmpty.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel2))),
    hAt2, hOn2⟩

private theorem cap_arrives_lift_empty
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {now : U64} {b : fictionet_interface_packets.ToIp (Slice U8)}
    (h1280 : 1280 ≤ c₀.mtu.val)
    (hEmpty : IpNativeEmptyRoutes s)
    (hArr : IpNativeCapEvolvedArrives (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h now b) :
    let m := ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
          ∃ s'' es', m.refused s' now why = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
        ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
          Rel s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))) := by
  obtain ⟨a, s', hrun, hhands, hbody⟩ := hArr
  have hEmpty' : IpNativeEmptyRoutes s' := ip_arrive_keeps_empty_routes hrun hEmpty
  refine ⟨a, s', hrun, hhands, ?_⟩
  rcases hbody with ⟨es, hNotHeld, hAt, hOn, hHeld, hRef⟩ | ⟨rfl, hOwes, es, hCtrl, hCap', hAt, hOn⟩
  · left
    refine ⟨es, fun hnh => cap_empty_of_ge_1280 h1280 (hNotHeld hnh) hEmpty', hAt, hOn,
      fun hh => cap_heldThen_lift_empty h1280 hEmpty' (hHeld hh), fun u hu why hbu => ?_⟩
    obtain ⟨s'', es', hrf, hCap'', hAt', hOn'⟩ := hRef u hu why hbu
    exact ⟨s'', es', hrf,
      cap_empty_of_ge_1280 h1280 hCap'' (hEmpty'.of_sameRouteLens (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws hrf))),
      hAt', hOn'⟩
  · right
    exact ⟨rfl, hOwes, es, hCtrl, cap_empty_of_ge_1280 h1280 hCap' hEmpty', hAt, hOn⟩

/-- The two relations say the same of a state. -/
theorem ipNativeCapEvolvedRel_eq {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} :
    IpNativeCapEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor = IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor := by
  funext s l h
  exact propext ⟨fun ⟨_, _, _, _, _, _, atSt⟩ => ⟨_, _, _, _, _, _, atSt.toNativeAt⟩,
    fun ⟨_, _, _, _, _, _, atSt⟩ => ⟨_, _, _, _, _, _, atSt.toCap⟩⟩

/-- Full-range (`68..65535`) arrival on `IpNativeEmptyRoutesCapRel` under
link notice evidence `linkSixNoticeMtuOk c₀.mtu` (zero `SixFitBounds`, zero
low-MTU premise, zero IP arrival premise). -/
theorem ipNativeEmptyRoutesCapRel_arrive_full_range
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (deviceMtu : U32) (hMtuEq : deviceMtu.val = c₀.mtu.val)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (rel : IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hClk : s.host.now.val ≤ callTime now)
    (hEv : linkSixNoticeMtuOk deviceMtu b) :
    let m := ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
          ∃ s'' es', m.refused s' now why = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
        ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
          Rel s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))) := by
  by_cases h1280 : 1280 ≤ c₀.mtu.val
  · obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, hEmpty, _⟩ := rel
    have hr4 : r4 = [] := atSt.inv.shadowInv.routes4Take.symm.trans hEmpty.1
    have hr6 : r6 = [] := atSt.inv.shadowInv.routes6Take.symm.trans hEmpty.2
    subst hr4; subst hr6
    have h576 : 576 ≤ c₀.mtu.val := by omega
    apply cap_arrives_lift_empty h1280 hEmpty
    cases b with
    | Packet pkt =>
      cases pkt with
      | Ipv4 p link => exact ipNativeCapEvolvedAt_arrive_v4_empty_of_ge_576 now p link h576 atSt
      | Ipv6 p mc =>
        unfold IpNativeCapEvolvedArrives
        rw [ipNativeCapEvolvedRel_eq]
        exact atSt.toNativeAt.arrive_v6 now p mc hClk
      | Failure f => exact ipNativeCapEvolvedRel_notice_failure now f ⟨c, e4, e6, [], [], st, atSt⟩
    | Unreachable u =>
      exact ipNativeCapEvolvedRel_notice_unreachable now u ⟨c, e4, e6, [], [], st, atSt⟩
    | Parameters p =>
      exact ipNativeCapEvolvedRel_notice_parameters now p (fun _ _ => h1280) ⟨c, e4, e6, [], [], st, atSt⟩
    | Address r =>
      exact ipNativeCapEvolvedRel_notice_address now r h1280 ⟨c, e4, e6, [], [], st, atSt⟩
  · have hLt : c₀.mtu.val < 1280 := by omega
    obtain ⟨relE, unassigned⟩ :=
      (ipNativeEmptyRoutesCapRel_iff_of_lt_1280 hLt).mp rel
    have hEmpty := relE.2
    have cap : ∀ {s₁ l₁ h₁}, IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s₁ l₁ h₁ →
        IpNativeEmptyRoutes s₁ →
        Keeps (fun view after => after.addresses6 = view.addresses6) (ipMem R MB) s s₁ →
        IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s₁ l₁ h₁ := by
      intro s₁ l₁ h₁ rel' empty kept
      have ⟨_, _, _, _, _, _, at₀⟩ := relE.1
      have ⟨_, _, _, _, _, _, at₁⟩ := rel'
      obtain ⟨v₀, rv₀⟩ := IpReads.exists StackDriven.ipMem_laws s
      obtain ⟨v₁, rv₁, same6⟩ := kept v₀ rv₀
      have h₀ := (at₀.inv.routed.addresses6_empty_iff rv₀ at₀.inv.six.held_assigned
        (by have hlim := congrArg (·.1.2) at₀.places.1; dsimp only [tableLimits] at hlim; rw [hlim]; decide)).mpr unassigned
      have h₁ := (at₁.inv.routed.addresses6_empty_iff rv₁ at₁.inv.six.held_assigned
        (by have hlim := congrArg (·.1.2) at₁.places.1; dsimp only [tableLimits] at hlim; rw [hlim]; decide)).mp (same6.trans h₀)
      exact (ipNativeEmptyRoutesCapRel_iff_of_lt_1280 hLt).mpr ⟨⟨rel', empty⟩, h₁⟩
    have other : match (generalizing := false) b with | .Address _ | .Parameters _ => False | _ => True := by
      cases b with
      | Parameters _ | Address _ =>
        have hGe : 1280 ≤ deviceMtu.val := hEv
        omega
      | Packet _ | Unreachable _ => trivial
    have hFit : (match (generalizing := false) b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True) := by
      cases b with
      | Parameters _ | Address _ =>
        have hGe : 1280 ≤ deviceMtu.val := hEv
        omega
      | Packet _ | Unreachable _ => trivial
    exact ipNativeEmptyRoutesRel_arrive now b relE hClk hFit
      (fun _ => ipNativeLowMtuPacketObligation) |> fun hArr => by
        obtain ⟨a, s', hrun, hhands, hbody⟩ := hArr
        have hEmpty' : IpNativeEmptyRoutes s' := ip_arrive_keeps_empty_routes hrun hEmpty
        have same6 := IpLayerTop.arrive_keeps_addresses6 StackDriven.ipMem_laws other hrun
        refine ⟨a, s', hrun, hhands, ?_⟩
        rcases hbody with ⟨es, hNotHeld, hAt, hOn, hHeld, hRef⟩ | ⟨rfl, hOwes, es, hCtrl, hEv', hAt, hOn⟩
        · left
          refine ⟨es, fun hnh => cap (hNotHeld hnh) hEmpty' same6, hAt, hOn,
            fun hh => by
              obtain ⟨⟨s0, es0, hRel0, hEv0, hAt0, hOn0⟩, u, hH, hSome⟩ := hHeld hh
              refine ⟨⟨s0, es0, hRel0, cap hEv0 (hEmpty'.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel0)))
                (same6.trans (fun _ _ _ h1 h2 => h2.trans h1) (IpLayerTop.release_keeps_addresses6 StackDriven.ipMem_laws hRel0)), hAt0, hOn0⟩, u, hH, fun x hx => ?_⟩
              obtain ⟨⟨s1, es1, hRel1, hEv1, hAt1, hOn1⟩, hRefH⟩ := hSome x hx
              refine ⟨⟨s1, es1, hRel1, cap hEv1 (hEmpty'.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel1)))
                (same6.trans (fun _ _ _ h1 h2 => h2.trans h1) (IpLayerTop.release_keeps_addresses6 StackDriven.ipMem_laws hRel1)), hAt1, hOn1⟩, fun why hbu => ?_⟩
              obtain ⟨tag, hRT, s2, es2, hRel2, hEv2, hAt2, hOn2⟩ := hRefH why hbu
              exact ⟨tag, hRT, s2, es2, hRel2, cap hEv2 (hEmpty'.of_sameRouteLens (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws hRel2)))
                (same6.trans (fun _ _ _ h1 h2 => h2.trans h1) (IpLayerTop.release_keeps_addresses6 StackDriven.ipMem_laws hRel2)), hAt2, hOn2⟩,
            fun u hu why hbu => ?_⟩
          obtain ⟨s'', es', hrf, hEv'', hAt', hOn'⟩ := hRef u hu why hbu
          exact ⟨s'', es', hrf, cap hEv'' (hEmpty'.of_sameRouteLens (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws hrf)))
            (same6.trans (fun _ _ _ h1 h2 => h2.trans h1) (IpLayerTop.refused_keeps_addresses6 StackDriven.ipMem_laws hrf)), hAt', hOn'⟩
        · right
          exact ⟨rfl, hOwes, es, hCtrl, cap hEv' hEmpty' same6, hAt, hOn⟩

/-- Complete full-range (`68..65535`) `IpAdmittedClockSpec` for
`IpNativeEmptyRoutesCapRel` over the unchanged `ipNativeEvolvedRfc`, carrying
link arrival evidence `some (linkSixNoticeMtuOk deviceMtu)` with zero `SixFitBounds`,
zero low-MTU premise, and zero IP arrival premise. -/
theorem ipNativeEmptyRoutesCapRel_admittedClockSpec_full_range
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (deviceMtu : U32) (hMtuEq : deviceMtu.val = c₀.mtu.val) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEmptyRoutesCapRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true
      (some (linkSixNoticeMtuOk deviceMtu)) where
  kept := fun rel => rel.kept
  expireAt := fun now rel hClk => ipNativeEmptyRoutesCapRel_expire now rel hClk
  arriveAt := fun now b rel hClk hEv =>
    ipNativeEmptyRoutesCapRel_arrive_full_range deviceMtu hMtuEq now b rel hClk hEv
  call := fun {s l h} now q adm rel => by
    cases q with
    | maxSizes query =>
      obtain ⟨ans, es, hcall, hcap', hAt, hOn⟩ := ipNativeCapEvolvedRel_call_maxSizes now query rel.1
      exact ⟨.sizes ans, s, es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
        ⟨hcap', rel.2.1, rel.2.2⟩, hAt, hOn⟩
    | pathTooBig report =>
      obtain ⟨s', es, hcall, hSixEq, hcap', hAt, hOn⟩ := ipNativeCapEvolvedRel_call_pathTooBig now report rel.1
      exact ⟨.taken, s', es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
        ⟨hcap', rel.2.1.of_sameRouteLens ((SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws hcall)).settled),
          fun hLt => by rw [hSixEq]; exact rel.2.2 hLt⟩,
        hAt, hOn⟩
    | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ => exact False.elim adm
  pull := fun {s l h} now rel =>
    ⟨.Nothing, s, [], pull_spec (ipMem R MB) s now,
      (by simpa [Machines.Calls.pulled] using rel), (fun _ hm => by cases hm),
      (fun hrec => by simpa using hrec), (fun _ h0 => by cases h0)⟩
  headerDecision := fun {s l h} rq rel => by
    obtain ⟨o, header, _⟩ := ipNativeCapEvolvedRel_header_of_empty_routes rq rel.1 rel.2.1.1 rel.2.1.2
    have decision := layer_header_of_host header
    refine ⟨o, s, decision, rel, decision, fun hd isReady => ?_⟩
    subst o
    obtain ⟨headerBound, least, _⟩ := IpLayerPads.header_shape (ipMem R MB) s rq hd header
    exact ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _⟩
  header := fun {s l h} rq rel => by
    obtain ⟨o, header, ready, later, never⟩ :=
      ipNativeCapEvolvedRel_header_of_empty_routes rq rel.1 rel.2.1.1 rel.2.1.2
    have decision := layer_header_of_host header
    refine ⟨o, s, decision, rel, decision, ?_, later, ?_⟩
    · intro hd isReady; subst o
      obtain ⟨headerBound, least, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) s rq hd header
      refine ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _, ?_, ?_⟩
      · intro now clock out fits sized
        obtain ⟨next, out', events, wrapped, hSixEq, payload, live, atTime, onTime⟩ :=
          (ready hd rfl).1 now clock out fits sized
        have length := ip_wrap_length wrapped
        have noPadding : pad hd.least.val out'.val = out'.val :=
          pad_of_le (by rw [least]; exact Nat.zero_le _)
        refine ⟨next, out', events, wrapped, length, payload, ?_, ?_, atTime, onTime⟩
        · rw [noPadding]
          change out'.length = hd.requested.bytes.val
          change out.length - hd.len.val = rq.payload.val at sized
          rw [length, bytes]; omega
        · have hRel' : IpNativeEmptyRoutesCapRel c₀ e4₀ g4 g6 six₀ ctor next (l ++ events)
              (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
                .down (.unit hd.requested out'.val)]) :=
            ⟨live, rel.2.1.of_sameRouteLens ((SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws wrapped).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled),
              fun hLt => by rw [hSixEq]; exact rel.2.2 hLt⟩
          simpa only [noPadding] using hRel'
      · intro f selected
        obtain ⟨g, href, hnow⟩ := (ready hd rfl).2 f selected
        refine ⟨g, href, fun now => ?_⟩
        obtain ⟨es, hcap', hAt, hOn⟩ := hnow now
        exact ⟨es, ⟨hcap', rel.2.1, rel.2.2⟩, hAt, hOn⟩
    · intro f hNev now
      obtain ⟨es, hcap', hAt, hOn⟩ := never f hNev now
      exact ⟨es, ⟨hcap', rel.2.1, rel.2.2⟩, hAt, hOn⟩
  want := fun {s l h} now rq rel => by
    obtain ⟨o, header, _⟩ := ipNativeCapEvolvedRel_header_of_empty_routes rq rel.1 rel.2.1.1 rel.2.1.2
    obtain ⟨s', es, hw, hSixEq, hcap', hAt, hOn⟩ :=
      ipNativeCapEvolvedRel_want_of_header now rq rel.1 ⟨o, s, layer_header_of_host header⟩
    exact ⟨s', es, hw,
      ⟨hcap', rel.2.1.of_sameRouteLens ((SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws hw)).settled),
        fun hLt => by rw [hSixEq]; exact rel.2.2 hLt⟩,
      hAt, hOn⟩
  prepareAt := fun {s l h} now rel hClk => by
    obtain ⟨o, written, events, hprep, reached, atTime, ready, idle⟩ :=
      ipNativeEmptyRoutesCapRel_prepare_spec now rel hClk
    refine ⟨o, written, events, hprep, reached, atTime, ?_, idle⟩
    intro hd isSome; subst o
    have front := ip_prepare_some_front hprep
    obtain ⟨timely, fitLarge⟩ := ready hd rfl
    have fits : IpNativeCapPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor written (l ++ events) h := by
      by_cases small : written.host.config.mtu.val ≤ 1280
      · exact ipNativeCapPreparedFrameFits_of_mtu_le_1280 small
      · exact fitLarge (by omega)
    obtain ⟨_, _, _, _, _, state, post⟩ := reached.1
    obtain ⟨candidate, read, empty, nonempty⟩ :=
      front_spec (ipMem R MB) written.host.icmp state.q.owed post.inv.shadowInv.owed
    have candidateEq := Library.ok_inj (read.symm.trans front)
    cases queue : state.q.owed with
    | nil => rw [empty queue] at candidateEq; cases candidateEq
    | cons frame rest =>
      obtain ⟨actual, actualEq, size, bounded, _, bytes, _, _⟩ := nonempty frame rest queue
      have same := Option.some.inj (actualEq.symm.trans candidateEq)
      refine ⟨same ▸ bounded.trans post.inv.shadowInv.icmpSizeMax, same ▸ size.trans bytes.symm,
        timely, ?_, ?_, ?_⟩
      · intro input inputLength
        obtain ⟨s'', out', es', hemit, hSixEq, hcap'', hAt', hOn'⟩ :=
          ipNativeCapEvolvedRel_prepared_emit now input reached.1 front fits inputLength
        exact ⟨s'', out', es', hemit, (ip_emit_length hemit).trans inputLength,
          ⟨hcap'', reached.2.1.of_sameRouteLens ((SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws hemit)).settled),
            fun hLt => by rw [hSixEq]; exact reached.2.2 hLt⟩,
          hAt', hOn'⟩
      · intro f
        obtain ⟨s'', es', huns, hSixEq, hcap'', hAt', hOn'⟩ :=
          ipNativeCapEvolvedRel_prepared_unsent now f reached.1 front
        exact ⟨s'', es', huns,
          ⟨hcap'', reached.2.1.of_sameRouteLens ((SameFitted.of (IpLayerTop.unsent_reads StackDriven.ipMem_laws huns)).settled),
            fun hLt => by rw [hSixEq]; exact reached.2.2 hLt⟩,
          hAt', hOn'⟩
      · obtain ⟨s'', es', hdef, hSixEq, hDefThen, hAt', hOn'⟩ :=
          ipNativeCapEvolvedRel_prepared_deferred now hd.requested reached.1
        have hDefLift : DeferredThen (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
            (IpNativeEmptyRoutesCapRel c₀ e4₀ g4 g6 six₀ ctor) s'' (l ++ events) es' h hd.requested now := by
          obtain ⟨hRelD, hTail⟩ := hDefThen
          exact ⟨⟨hRelD, reached.2.1.of_sameRouteLens ((SameFitted.of (IpLayerTop.deferred_reads StackDriven.ipMem_laws hdef)).settled),
            fun hLt => by rw [hSixEq]; exact reached.2.2 hLt⟩, hTail⟩
        exact ⟨s'', es', hdef, hDefLift, hAt', hOn'⟩
  unblocked := fun {s l h} rel => by
    obtain ⟨s', hunb, hSixEq, hcap'⟩ := ipNativeCapEvolvedRel_unblocked_spec rel.1
    exact ⟨s', hunb,
      ⟨hcap', rel.2.1.of_sameRouteLens ((SameFitted.of_reads fun _ => IpLayerTop.unblocked_reads hunb).settled),
        fun hLt => by rw [hSixEq]; exact rel.2.2 hLt⟩⟩
  wake := fun rel => ipNativeCapEvolvedRel_wake_spec rel.1

end CapArriveFullRange

end StackGlue.Poll
