import StackProofs.Top.Glue.PollPublicPollJoinIpLog
import StackProofs.Top.Glue.PollNativeUnifiedIpHeader
import StackProofs.Top.Glue.PollNativeUnifiedIpWrap4
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderNever4
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderRefusal4

/-! Native IPv4 header continuations and dispatch over the reached route tables. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

theorem IpNativeUnifiedAt.header_never_v4_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 4#usize}
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Never why)) (now : U64) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨ev, step, ids, six, below, above, up, down, untimed⟩ :=
    ipNativeRoutedInv_header_never4_event atSt.inv atSt.aged atSt.hostConfig_eq
      (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.noStale4 destination header
  exact atSt.record_header_never_quiet htail header now ev (ipEvQuiet_of_evolved_preservesSix six)
    step ids below above up down untimed

theorem IpNativeUnifiedAt.header_never_v4
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 4#usize}
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Never why)) (now : U64) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨es, hrel, hAt, hOn⟩ := atSt.header_never_v4_quiet (apart := True) .refl destination header now
  exact ⟨es, hrel.1, hAt, hOn⟩

theorem IpNativeUnifiedAt.headerRefusal_v4_quiet
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (f : SendRefusal) (selectedLink : Bool) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer im) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        ipOffTurn es = [] ∧
        r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨g, refused, reason⟩ := configured_headerRefusal_ok s hd.len f selectedLink
  refine ⟨g, refused, reason, fun now => ?_⟩
  let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
  obtain ⟨_, _, reasonSh, e, step, ids, six, below, above, up, down, untimed⟩ :=
    ipNativeRoutedInv_header_refusal4_event atSt.inv atSt.aged
      atSt.hostConfig_eq (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.noStale4 destination header f selectedLink (r.clock l now)
  let ev : IpNativeRoutedEv := .evolved e
  have localRun := CountedRun.one (S := IpNativeRoutedStep c₀) (ev := ev)
    ⟨step, IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above above)⟩
    (ids (IpLayerId4.hostIds s.host))
  let xs : List IpEv := [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]
  have reached := atSt.of_unjudged_suffix (xs := xs) localRun (atSt.hops_after localRun.runs (touchesHops4_of_request above))
    atSt.inv (.refl s) rfl rfl rfl atSt.v6_entries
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
    (.inl (unjudged_of_request above))
    (·.refuse atSt.kept.up rfl (by simp [xs]) (by rw [show ipNativeRoutedUp c₀ ev = _ from up]; nofun)
      fun _ _ _ _ none_ => nomatch (show ipNativeRoutedBelow c₀ ev = _ from below).symm.trans none_)
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) [ev] := by
    intro event member t time
    rw [List.mem_singleton.mp member, show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time ev = none from untimed] at time
    cases time
  exact ⟨[ev], ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail.snoc (ipEvQuiet_of_evolved_preservesSix six)⟩, by
      simp [ipOffTurn, offTurn_of_asked (c₀ := c₀) (ev := ev)
        (.inr ⟨RfcFormIpReading.ipRequestOf rq, by rw [show ipNativeRoutedAbove c₀ ev = _ from above]; exact List.mem_singleton_self _⟩)],
    ipOwnClock_at timed,
    fun _ => atSt.onTime_from reached timed rfl⟩

theorem IpNativeUnifiedAt.headerRefusal_v4
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (f : SendRefusal) (selectedLink : Bool) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer im) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨g, refused, reason, rest⟩ := atSt.headerRefusal_v4_quiet (apart := True) .refl destination header f selectedLink
  refine ⟨g, refused, reason, fun now => ?_⟩
  obtain ⟨es, hrel, -, timed, onTime⟩ := rest now
  exact ⟨es, hrel.1, timed, onTime⟩

theorem IpNativeUnifiedAt.header_v4_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (rq : IpSend U32 Unit) {da : Array U8 4#usize}
    (destination : rq.destination = .V4 da) :
    IpNativeUnifiedHeaderClauseQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h rq := by
  let live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atSt⟩
  obtain ⟨o, header⟩ := ipNativeUnifiedRel_header_totality rq live
  refine ⟨o, header, ?_, ?_, ?_⟩
  · intro hd eq
    subst o
    refine ⟨?_, ?_⟩
    · intro now _ out fits payload
      obtain ⟨_, _, bytes⟩ := IpLayerPads.header_shape (ipMem im) s rq hd header
      have length : out.length = hd.requested.bytes.val := by omega
      obtain ⟨s', out', es, _, actual, _, same, _, _, _, _, reached, timed, onTime⟩ :=
        atSt.wrap_v4_quiet htail destination header now out length
      exact ⟨s', out', es, actual, same, reached, timed, onTime⟩
    · intro f selected
      obtain ⟨g, actual, _, reached⟩ := atSt.headerRefusal_v4_quiet htail destination header f selected
      exact ⟨g, actual, fun now => let ⟨es, after, _, timed⟩ := reached now; ⟨es, after, timed⟩⟩
  · intro eq
    subst o
    exact ipNativeUnifiedRel_header_later live header
  · intro why eq now
    subst o
    exact atSt.header_never_v4_quiet htail destination header now

theorem IpNativeUnifiedAt.header_v4
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (rq : IpSend U32 Unit) {da : Array U8 4#usize}
    (destination : rq.destination = .V4 da) :
    IpNativeUnifiedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq :=
  (atSt.header_v4_quiet (apart := True) .refl rq destination).imp (fun h => h.1)

/-- The reached route tables give the header clause for either address family,
keeping the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedRel.header_quiet
    {c₀ e4₀ g4 g6 six₀ ctor s l₀ l h}
    (rq : IpSend U32 Unit)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedHeaderClauseQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h rq := by
  obtain ⟨rel, htail⟩ := rel
  obtain ⟨_, _, _, _, atSt⟩ := rel.at_live_routes rfl
  cases destination : rq.destination with
  | V4 da => exact atSt.header_v4_quiet htail rq destination
  | V6 da => exact atSt.header_v6_quiet htail rq destination

/-- The reached route tables give the header clause for either address family. -/
theorem IpNativeUnifiedRel.header
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (rq : IpSend U32 Unit)
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor s l h) :
    IpNativeUnifiedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq :=
  (IpNativeUnifiedRel.header_quiet (apart := True) rq ⟨rel, .refl⟩).imp (fun h => h.1)

#print axioms IpNativeUnifiedAt.header_never_v4_quiet
#print axioms IpNativeUnifiedAt.headerRefusal_v4_quiet
#print axioms IpNativeUnifiedRel.header_quiet
#print axioms IpNativeUnifiedAt.header_never_v4
#print axioms IpNativeUnifiedAt.headerRefusal_v4
#print axioms IpNativeUnifiedRel.header

end StackGlue.Poll
