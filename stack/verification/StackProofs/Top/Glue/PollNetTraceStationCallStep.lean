import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceStationCallLink
import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedSetter

/-! # The stack's address setter at a reached state

On Ethernet the native call changes the Link's address and no other field of the
state. The model gets one event at the end of the Link log, and nothing crosses a
side of the Link. On bare IP the stack's setter answers false and nothing changes.
The call has no clock: the event takes the place in the log where the call was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- The native state with the station at `address`: the device, the sockets, IP, the stack's clocks and
every other field of the Link are those of `before`. -/
def EgressState.withStation {p : PublicProfile} (before : p.State) (address : Std.Array U8 6#usize) : p.State :=
  before.withStack { before.ifaceState.stack with link := withStationAddress before.ifaceState.stack.link address }

/-- The model after the setter: the same, with the event last in the Link log. -/
def PublicModel.withStation (model : PublicModel p) (address : Std.Array U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false) : PublicModel p :=
  { model with linkLog := model.linkLog ++ [setAddressEv address individual] }

section Base

variable {b : PublicBase p} {link : StackDriven.LinkState} {target : U64} {l : List LinkConfigEv} {h : List PollLinkEv}

private theorem base_stage : b.linkClock.Stage =
    (configuredLinkStagedClockLaws p.R p.MB b.linkCfg b.mtu b.medium).Stage := by
  have cast_stage : ∀ {Rel Rel' : StackDriven.LinkState → List LinkConfigEv → List PollLinkEv → Prop}
      (same : Rel = Rel') (laws : LinkStagedClockLaws p.R p.MB Rel), (same ▸ laws).Stage = laws.Stage := by
    intro _ _ same _; cases same; rfl
  exact cast_stage b.linkRel.symm _

theorem publicStage_address_at (ethernet : b.medium = .Ethernet) (staged : b.linkClock.Stage link target l h) :
    LinkAddressAt b.linkCfg l link := by
  rw [base_stage, ethernet] at staged
  exact configuredLinkStage_address_at staged

theorem publicRel_address_at (ethernet : b.medium = .Ethernet) (rel : b.link.Rel₁ link l h) :
    LinkAddressAt b.linkCfg l link := by
  rw [b.linkRel, ethernet] at rel
  exact configuredLinkRel_address_at rel

private theorem publicStage_set_address (ethernet : b.medium = .Ethernet) (staged : b.linkClock.Stage link target l h)
    (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    b.linkClock.Stage (withStationAddress link address) target (l ++ [setAddressEv address individual]) h := by
  rw [base_stage, ethernet] at staged ⊢
  exact configuredLinkStage_set_address staged address individual

private theorem publicRel_set_address (ethernet : b.medium = .Ethernet) (rel : b.link.Rel₁ link l h)
    (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    b.link.Rel₁ (withStationAddress link address) (l ++ [setAddressEv address individual]) h := by
  rw [b.linkRel, ethernet] at rel ⊢
  exact configuredLinkRel_set_address rel address individual

private theorem publicLower_kept {ipCfg : fictionet_layer_ip.Config} {ipStart} {stack : Stack p.R p.MB}
    {il : List IpNativeRoutedEv} {ih : List IpLayerTop.IpEv}
    (lower : ColdWildcardLowerAt b.link b.linkClock ipCfg [] [] [] publicInitialSix ipStart stack target l h il ih) :
    Machines.Calls.Kept b.link.r₁ _root_.Link.Calls.linkReading l h := by
  rcases lower with staged | still
  · exact b.link.m₁.kept (b.linkClock.at_target staged.link)
  · exact b.link.m₁.kept still.link

end Base

/-- A reached state stays reached at another station address. -/
theorem PublicReached.withStation (reached : PublicReached p before model)
    (ethernet : before.ifaceState.stack.link.medium = .Ethernet) (address : Std.Array U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    PublicReached p (EgressState.withStation before address) (model.withStation address individual) := by
  have lower : ColdWildcardLowerAt model.base.link model.base.linkClock model.base.ipCfg [] [] [] publicInitialSix
      model.base.ipStart (unlimitedStack (EgressState.withStation before address).ifaceState.stack) model.linkTarget
      (model.linkLog ++ [setAddressEv address individual]) model.linkEvents model.ipLog model.ipEvents :=
    reached.lower.lower.imp
      (fun staged => { staged with
        link := publicStage_set_address (reached.lower.medium.symm.trans ethernet) staged.link address individual })
      (fun still => { still with
        link := publicRel_set_address (reached.lower.medium.symm.trans ethernet) still.link address individual })
  refine { reached with
    lower := ?_
    tcp := reached.tcp
    udp := { reached.udp with }
    crossed := { reached.crossed with
      lower := { reached.crossed.lower with lower := ?_ } } }
  · have old := reached.lower
    obtain ⟨due, linkClock, ipClock⟩ := old.ready
    have sources := old.sources
    constructor
    case lower => exact lower
    case ready => exact ⟨due, linkClock, ipClock⟩
    case sources => cases sources; constructor <;> assumption
    case installed => exact old.installed.of_same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals first
      | exact old.medium
      | exact old.marked
      | exact old.deviceMtu
      | exact old.maxTime
      | exact old.timeRead
      | exact old.owed
      | exact old.anyIpCopied
  · exact publicLower_kept lower

/-- A call that makes no call of IP and takes no device may show one event of the Link rule. -/
theorem station_valid {after : p.State} {address : Std.Array U8 6#usize}
    (individual : _root_.Link.Eth.isGroup (macOf address) = false) (call : PublicCall p before after)
    (device : call.DeviceCalls []) (ip : call.IpSteps []) :
    call.Valid p model (model.withStation address individual) [.linkStep (setAddressEv address individual)] := by
  have follows : model.Follows [.linkStep (setAddressEv address individual)] (model.withStation address individual) := by
    constructor <;> first | exact IpOwedPoint.GoesOn.refl _ | rfl | exact (List.append_nil _).symm
  constructor
  case follows => exact follows
  case device => exact device
  case ipSteps => exact ⟨[], ip, .none follows rfl rfl rfl List.prefix_rfl⟩
  case frames => rfl
  case bypass => intro _ held; cases List.mem_singleton.mp held
  all_goals exact fun _ held => nomatch held

/-- Every return of the stack's setter: its answer, the state it leaves, and the reached state
after it. -/
theorem stack_set_ethernet_addr_moves (reached : PublicReached p before model)
    {address : Std.Array U8 6#usize} {answer : Bool} {next : Stack p.R p.MB}
    (ran : Stack.set_ethernet_addr before.ifaceState.stack address = ok (answer, next))
    (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    (before.ifaceState.stack.link.medium = .Ethernet ∧ answer = true ∧
      before.withStack next = EgressState.withStation before address ∧
      PublicReached p (before.withStack next) (model.withStation address individual)) ∨
    (before.ifaceState.stack.link.medium = .Ip ∧ answer = false ∧ before.withStack next = before ∧
      PublicReached p (before.withStack next) model) := by
  rcases stack_set_ethernet_addr_reached ran (stationAddressReached_start _) with
    ⟨ethernet, yes, rfl, _⟩ | ⟨bare, no, rfl⟩
  · exact .inl ⟨ethernet, yes, rfl, reached.withStation ethernet address individual⟩
  · exact .inr ⟨bare, no, rfl, reached⟩

#print axioms PublicReached.withStation
#print axioms station_valid
#print axioms stack_set_ethernet_addr_moves

end StackGlue.Poll
