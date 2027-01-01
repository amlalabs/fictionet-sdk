import IpLayer.Top.Inside.SameHost
import IpLayer.Top.Settings.LinkReports
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollNativeUnifiedCapNotices

/-! The link's reports about IPv6, its parameters and its addresses, on the unified native relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerTop IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop} {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {s : StackDriven.IpState im}

/-- A notice that IP took as the report `report` of the link, done at once. -/
private theorem IpNativeUnifiedAt.reported {c e4 e6 r4 r6 st limits hosted hosted' k wait s' event st'} {now : U64}
    {told : fictionet_interface_packets.ToIp (Slice U8)} {report : Whole.Ev}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (tail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (here : CallsAt (ipMem im) c₀ limits hosted k s st) (counted : k.errors4 = errorTimes4 l)
    (kind : (∃ link, report = .linkMtu link) ∨ ∃ address, report = .linkAddress address)
    (read : ∀ before, ipEvolvedBelow c₀ (.normal report) = [RfcFormIpReading.ipReading.below before (.record told)])
    (ran : (ipTakes im).arrive s now told = ok (.Done, s')) (is : ReportEvent report (st.clock now) hosted event hosted')
    (logged : IpNativeRoutedStep c₀ st event st') (aged : st'.q.aged = st.q.aged)
    (after : CallsAt (ipMem im) c₀ limits hosted' { k with offered := none, wait } s' st') :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now told := by
  have ids : RoutedIds c₀ st k.ids event st' k.ids := by
    rcases kind with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases is <;> first | exact .still rfl | exact ⟨le_rfl, rfl, rfl⟩
  rcases kind with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases is <;>
    exact atSt.notice_arrives_quiet tail (by simp [IpEvQuiet, IpNativeRoutedEv.refusedInside, StackAccept.insideOnly]) rfl ran
      (atSt.goes_quietly here counted after (.one logged ids) ⟨read _, rfl, .nil, .nil⟩
        (aged.trans (atSt.untimed (latest_singleton_none _ _ rfl))) (atSt.control.step logged)
        (atSt.passed.append (by simp [answer])) (loopback := logged.same_loopback nofun nofun nofun))

theorem ipNativeUnifiedRel_notice_parameters_quiet (now : U64) (told : fictionet_interface_packets.LinkParameters)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Parameters told) := by
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, tail⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨_, _, _, _, _, ran, event, logged, aged, after, -⟩ := here.arrive_parameters now told
  exact atSt.reported tail here counted (.inl ⟨_, rfl⟩) (fun _ => rfl) ran event logged aged after

theorem ipNativeUnifiedRel_notice_address_quiet (now : U64) (told : fictionet_interface_packets.AddressReport)
    (wide : 1280 ≤ c₀.mtu.val) (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Address told) := by
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, tail⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨_, _, _, _, _, ran, event, logged, aged, after, -⟩ := here.arrive_address now told wide
  exact atSt.reported tail here counted (.inr ⟨_, rfl⟩) (fun _ => rfl) ran event logged aged after

end StackGlue.Poll
