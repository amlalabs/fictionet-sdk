import StackProofs.Top.Glue.PollNativeUnifiedIpHeader
import StackProofs.Top.Glue.PollNativeUnifiedIpWrap4
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderNever4
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderRefusal4

/-! Native IPv4 header continuations and dispatch over the reached route tables. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem IpNativeUnifiedAt.header_never_v4_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 4#usize}
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why)) (now : U64) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨ev, step, six, below, above, up, down, untimed⟩ :=
    ipNativeRoutedInv_header_never4_event atSt.inv.toRoutedInv atSt.aged atSt.hostConfig_eq (by rw [atSt.cfgBase])
      (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.noStale4 destination header
  exact atSt.record_header_never_quiet htail rq why now ev (ipEvQuiet_of_evolved_preservesSix six)
    step below above up down untimed

theorem IpNativeUnifiedAt.header_never_v4
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 4#usize}
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why)) (now : U64) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨es, hrel, hAt, hOn⟩ := atSt.header_never_v4_quiet .refl destination header now
  exact ⟨es, hrel.1, hAt, hOn⟩

theorem IpNativeUnifiedAt.headerRefusal_v4_quiet
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (f : SendRefusal) (selectedLink : Bool) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer R MB) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  let shadow : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  have shadowConfig : shadow.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    change (hostsOfConfig (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 shadow.q.six).now shadow.q = _
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six (atSt.inv.shadowRouted.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) atSt.inv.shadowRouted.loopback atSt.inv.shadowRouted.timeout4
  let sSh := withShadowSix s e6
  have headerSh : Host.header_for (ipMem R MB) sSh.host rq = ok (.Now hd) :=
    IpLayerTop.header_now_any_table (ipMem R MB) s.host _ _ header
  obtain ⟨g, refused, reason⟩ := configured_headerRefusal_ok s hd.len f selectedLink
  refine ⟨g, refused, reason, fun now => ?_⟩
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  obtain ⟨_, _, reasonSh, e, step, six, below, above, up, down, untimed⟩ :=
    ipNativeRoutedInv_header_refusal4_event (st := shadow) atSt.inv.shadowRouted atSt.aged
      shadowConfig (by rw [atSt.cfgBase]) (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.noStale4 destination headerSh f selectedLink (r.clock l now)
  let ev : IpNativeRoutedEv := .evolved e
  have localRun : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) [ev] shadow := by
    have initial : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) [] shadow := .nil rfl
    exact .snoc initial ⟨step, IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above above)⟩
  let xs : List IpEv := [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]
  have reached := atSt.of_routed_shadow_suffix (xs := xs) localRun
    (fun _ member => by obtain rfl := List.mem_singleton.mp member; exact six)
    atSt.inv.shadowRouted rfl rfl rfl rfl rfl atSt.v6_entries
    (by rw [IpLayerTop.latest_append, latest_singleton_none r ev untimed, Nat.max_zero]; exact atSt.now_eq)
    atSt.aged
    (by rw [List.flatMap_singleton, show ipNativeRoutedBelow c₀ ev = _ from below]
        simp [xs, tookBelow, RfcFormIpReading.ipReading, ipSendRefusalOf_eq])
    (by rw [List.flatMap_singleton, show ipNativeRoutedAbove c₀ ev = _ from above]; rfl)
    (by rw [List.flatMap_singleton, show ipNativeRoutedUp c₀ ev = _ from up]
        exact .cons (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq, reason, reasonSh]) .nil)
    (by rw [List.flatMap_singleton, show ipNativeRoutedDown c₀ ev = _ from down]
        exact .cons (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq]) .nil)
    (errorTimes4_request (rq := RfcFormIpReading.ipRequestOf rq)
      ⟨step, IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above above)⟩ above)
    (.inl (unjudged_of_request above)) (by simp [xs]) (touchesHops4_of_request above)
  have timed : r.At (r.clock l now) [ev] := by
    intro event member t time
    rw [List.mem_singleton.mp member, show r.time ev = none from untimed] at time
    cases time
  exact ⟨[ev], ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail.snoc (ipEvQuiet_of_evolved_preservesSix six)⟩, timed,
    fun _ later => ipNativeRouted_onTime_from_of_runs atSt.runsInit
      (fun k a member _ => atSt.inv.shadowRouted.sound k a member) reached.runsInit atSt.inv.shadowRouted.heldNone
      (atSt.inv.shadowRouted.owedFits atSt.mtu_eq_base) timed
      rfl later⟩

theorem IpNativeUnifiedAt.headerRefusal_v4
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (f : SendRefusal) (selectedLink : Bool) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer R MB) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨g, refused, reason, rest⟩ := atSt.headerRefusal_v4_quiet .refl destination header f selectedLink
  refine ⟨g, refused, reason, fun now => ?_⟩
  obtain ⟨es, hrel, timed, onTime⟩ := rest now
  exact ⟨es, hrel.1, timed, onTime⟩

theorem IpNativeUnifiedAt.header_v4_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (rq : IpSend U32 Unit) {da : Array U8 4#usize}
    (destination : rq.destination = .V4 da) :
    IpNativeUnifiedHeaderClauseQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h rq := by
  let live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atSt⟩
  obtain ⟨o, header⟩ := ipNativeUnifiedRel_header_totality rq live
  refine ⟨o, header, ?_, ?_, ?_⟩
  · intro hd eq
    subst o
    refine ⟨?_, ?_⟩
    · intro now _ out fits payload
      obtain ⟨_, _, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) s rq hd header
      have length : out.length = hd.requested.bytes.val := by omega
      obtain ⟨s', out', es, _, actual, _, same, _, _, _, _, _, reached, timed, onTime⟩ :=
        atSt.wrap_v4_quiet htail destination header now out length
      exact ⟨s', out', es, actual, same, reached, timed, onTime⟩
    · intro f selected
      obtain ⟨g, actual, _, reached⟩ := atSt.headerRefusal_v4_quiet htail destination header f selected
      exact ⟨g, actual, reached⟩
  · intro eq
    subst o
    exact ipNativeUnifiedRel_header_later live header
  · intro why eq now
    subst o
    exact atSt.header_never_v4_quiet htail destination header now

theorem IpNativeUnifiedAt.header_v4
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (rq : IpSend U32 Unit) {da : Array U8 4#usize}
    (destination : rq.destination = .V4 da) :
    IpNativeUnifiedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq :=
  (atSt.header_v4_quiet .refl rq destination).imp (fun h => h.1)

/-- The reached route tables give the header clause for either address family,
keeping the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedRel.header_quiet
    {c₀ e4₀ g4 g6 six₀ ctor s l₀ l h}
    (rq : IpSend U32 Unit)
    (rel : IpQuietFrom (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedHeaderClauseQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h rq := by
  obtain ⟨rel, htail⟩ := rel
  obtain ⟨_, _, _, _, atSt⟩ := rel.at_live_routes rfl
  cases destination : rq.destination with
  | V4 da => exact atSt.header_v4_quiet htail rq destination
  | V6 da => exact atSt.header_v6_quiet htail rq destination

/-- The reached route tables give the header clause for either address family. -/
theorem IpNativeUnifiedRel.header
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rq : IpSend U32 Unit)
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeUnifiedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq :=
  (IpNativeUnifiedRel.header_quiet rq ⟨rel, .refl⟩).imp (fun h => h.1)

#print axioms IpNativeUnifiedAt.header_never_v4_quiet
#print axioms IpNativeUnifiedAt.headerRefusal_v4_quiet
#print axioms IpNativeUnifiedRel.header_quiet
#print axioms IpNativeUnifiedAt.header_never_v4
#print axioms IpNativeUnifiedAt.headerRefusal_v4
#print axioms IpNativeUnifiedRel.header

end StackGlue.Poll
