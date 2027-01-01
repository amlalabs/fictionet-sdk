import IpLayer.Top.Settings.HeaderRefused
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollPublicPollJoinIpLog

/-! # A refused datagram of a transport on IP's log -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop} {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s prepared : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h xs : List IpEv} {st : IpEvolvedState}
  {rq : IpSend U32 fictionet_interface_datagrams.Leading} {ev : IpEvolvedEv}

/-- The event of a request is no setting. -/
private theorem quiet_of_request {request : Whole.SendRequest} (above : ipEvolvedAbove c₀ ev = [.request request]) :
    IpEvQuiet apart (.evolved ev) := by
  cases ev with
  | commit => cases above
  | setting change => cases change <;> cases above
  | _ => exact ⟨⟨nofun, nofun⟩, rfl, nofun⟩

/-- The event of a refused request goes on the log: it changes nothing and takes no time. -/
private theorem IpNativeUnifiedAt.refuses (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (tail : EventTailFrom (IpEvQuiet apart) l₀ l) {below asked} {why : StackBoundary.SendRefusal} {told : SendRefusal}
    (refused : RefusedRequest c₀ st rq below asked why ev) (tells : Tells c₀ h xs [.evolved ev]) (up : ups xs = [.never told])
    (taken : ∀ b, .offered b ∉ xs)
    (sized : ∀ most, told = .TooLarge most → NamesMost c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l (.evolved ev) most)
    (now : U64) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ [.evolved ev]) (h ++ xs) ∧
      ipOffTurn [.evolved ev] = [] ∧ r.At (r.clock l now) [.evolved ev] ∧
      ∀ t, r.clock l now ≤ t → OnTime r l [.evolved ev] t t := by
  intro r
  obtain ⟨_, k, here, counted⟩ := atSt.calls
  have run := refused.run k.ids
  have step : IpNativeRoutedStep c₀ st (.evolved ev) st :=
    ⟨refused.step, IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above refused.above)⟩
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) [.evolved ev] := by
    intro event member t time
    rw [List.mem_singleton.mp member, show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time (.evolved ev) = none from refused.untimed]
      at time
    cases time
  have reached := atSt.goes_quietly here counted here run tells
    (atSt.untimed (latest_singleton_none r _ refused.untimed)) (atSt.control.step step (unjudged_of_request refused.above))
    (atSt.passed.refuse atSt.kept.up up taken (by rw [show ipNativeRoutedUp c₀ (.evolved ev) = _ from refused.up]; nofun) sized)
    (errorTimes4_request step refused.above) (touchesHops4_of_request refused.above)
  exact ⟨⟨⟨_, _, _, _, _, _, reached⟩, tail.snoc (quiet_of_request refused.above)⟩, by
      simp [ipOffTurn, offTurn_of_asked (c₀ := c₀) (ev := .evolved ev)
        (.inr ⟨_, by rw [show ipNativeRoutedAbove c₀ (.evolved ev) = _ from refused.above]; exact List.mem_singleton_self _⟩)],
    ipOwnClock_at timed, fun _ => atSt.onTime_from reached timed rfl⟩

/-- **IP refuses a datagram of a transport** when it is asked for the header. -/
theorem IpNativeUnifiedRel.header_never (rel : IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    {why : SendRefusal} (header : (ipLayer im).header s rq = ok (.Never why, prepared)) (now : U64) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ prepared (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, tail⟩ := rel
  obtain ⟨_, _, here, -⟩ := atSt.calls
  obtain ⟨rfl, ⟨ev, refused⟩, most⟩ := here.header_never header
  obtain ⟨reached, -, rest⟩ := atSt.refuses (xs := [.above (.request rq), .up (.never why)]) tail refused
    ⟨by simp [ipNativeRoutedBelow, refused.below, tookBelow],
      by simp [ipNativeRoutedAbove, refused.above, tookAbove, RfcFormIpReading.ipReading],
      by simp [ipNativeRoutedUp, refused.up, RfcFormIpReading.ipReading, ipSendRefusalOf_eq],
      by simp [ipNativeRoutedDown, refused.down]⟩ rfl (by simp) (fun size is_ req asked _ covered => by
        cases (show ipNativeRoutedAbove c₀ (.evolved ev) = _ from refused.above).symm.trans asked
        refine ⟨_, (atSt.control.reasons covered).control, (most size is_).trans ?_⟩
        change _ = StackAccept.pathTakes c₀ _ (sendKey (RfcFormIpReading.ipSendOf rq []))
        cases six : (sendKey (RfcFormIpReading.ipSendOf rq [])).ipv6 with
        | true => simp [pathCarries, StackAccept.pathTakes, six]
        | false => rw [pathTakes4 six]; simp [pathCarries, six]) now
  exact ⟨_, reached, rest⟩

/-- **The layer below refuses a datagram** that IP gave a header. What goes on the log gives the link no message that the host
owed. -/
theorem IpNativeUnifiedRel.header_refused
    (rel : IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    {head : layer.Header (Frame U32)} (header : (ipLayer im).header s rq = ok (.Now head, prepared)) (why : SendRefusal)
    (selected : Bool) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ answer, headerRefusal (ipLayer im) prepared head.len selected why = ok answer ∧ ∀ now : U64, ∃ es,
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ prepared (l ++ es)
        (h ++ [.above (.request rq), .down (.request head.requested), .unsent why, .up (.never answer)]) ∧
      ipOffTurn es = [] ∧ r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, tail⟩ := rel
  obtain ⟨_, _, here, -⟩ := atSt.calls
  obtain ⟨rfl, answer, ev, ran, same, refused⟩ := here.header_refused header why selected
  refine ⟨answer, ran, fun now => ⟨_, atSt.refuses tail refused
    ⟨by simp [ipNativeRoutedBelow, refused.below, tookBelow, RfcFormIpReading.ipReading, ipSendRefusalOf_eq],
      by simp [ipNativeRoutedAbove, refused.above, tookAbove, RfcFormIpReading.ipReading],
      by simp [ipNativeRoutedUp, refused.up, RfcFormIpReading.ipReading, ipSendRefusalOf_eq, same],
      by simp [ipNativeRoutedDown, refused.down, RfcFormIpReading.ipReading, ipAddrOf_eq]⟩ rfl (by simp)
    (fun _ _ _ _ none_ => nomatch (show ipNativeRoutedBelow c₀ (.evolved ev) = _ from refused.below).symm.trans none_) now⟩⟩

end StackGlue.Poll
