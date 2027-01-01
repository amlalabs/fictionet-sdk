import StackProofs.Top.Glue.PollPublicStackStep
import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceStationCallLink
import LinkLayer.Top.Hardware
import LinkLayer.Top.Form.PacketsUp

/-! # The stack's address setter at a reached state

On Ethernet, given an address that is neither zero nor a group, the native call
changes the Link's address and no other field of the state. The model gets one event
at the end of the Link log, and nothing crosses a side of the Link. Every other call
changes nothing: it answers true on bare IP given no address, false otherwise.
The call has no clock: the event takes the place in the log where the call was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState
open IpLayerTop
open LinkLayerForm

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

/-- Changing the station uses the same ARP rows and the same Link clock. -/
theorem PublicArpRecorded.station (prior : PublicArpRecorded p before.ifaceState model)
    (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    PublicArpRecorded p (EgressState.withStation before address).ifaceState (model.withStation address individual) := by
  intro eth clock latest
  change (linkConfigRfc model.base.linkCfg).latest (model.linkLog ++ [setAddressEv address individual]) = clock.val at latest
  have unchanged := linkConfig_latest_set_station (c := model.base.linkCfg) (log := model.linkLog)
  rw [show (linkConfigRfc model.base.linkCfg).latest (model.linkLog ++ [setAddressEv address individual]) =
    (linkConfigRfc model.base.linkCfg).latest model.linkLog from unchanged _] at latest
  exact (prior eth clock latest).set_station _ (by simp only [LinkReceiveLimit.limited_neighbours]; rfl) rfl

section Base

variable {b : PublicBase p} {link : p.link.State} {target : U64} {l : List LinkConfigEv} {h : List PollLinkEv}

theorem publicStage_address_at (ethernet : b.medium = .Ethernet) (staged : b.linkClock.Stage link target l h) :
    LinkAddressAt b.linkCfg l link := by
  rw [b.linkClock_stage, ethernet] at staged
  exact configuredLinkStage_address_at staged

theorem publicRel_address_at (ethernet : b.medium = .Ethernet) (rel : b.link.Rel₁ link l h) :
    LinkAddressAt b.linkCfg l link := by
  rw [b.linkRel, ethernet] at rel
  exact configuredLinkRel_address_at rel

private theorem publicStage_set_address (ethernet : b.medium = .Ethernet) (staged : b.linkClock.Stage link target l h)
    (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    b.linkClock.Stage (withStationAddress link address) target (l ++ [setAddressEv address individual]) h := by
  rw [b.linkClock_stage, ethernet] at staged ⊢
  exact configuredLinkStage_set_address staged address individual

private theorem publicRel_set_address (ethernet : b.medium = .Ethernet) (rel : b.link.Rel₁ link l h)
    (address : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf address) = false) :
    b.link.Rel₁ (withStationAddress link address) (l ++ [setAddressEv address individual]) h := by
  rw [b.linkRel, ethernet] at rel ⊢
  exact configuredLinkRel_set_address rel address individual

private theorem publicLower_kept {ipCfg : fictionet_layer_ip.Config} {ipStart} {stack : stackOn! p.link p.ip}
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
    (individual : _root_.Link.Eth.isGroup (macOf address) = false)
    (called : IfaceLinkCalled (EgressState.withStation before address).ifaceState) :
    PublicReached p (EgressState.withStation before address) (model.withStation address individual) := by
  have same : (unlimitedStack (EgressState.withStation before address).ifaceState.stack).link =
      withStationAddress (unlimitedStack before.ifaceState.stack).link address := limited_withStationAddress ..
  have lower : ColdWildcardLowerAt model.base.link model.base.linkClock model.base.ipCfg [] [] [] publicInitialSix
      model.base.ipStart (unlimitedStack (EgressState.withStation before address).ifaceState.stack) model.linkTarget
      (model.linkLog ++ [setAddressEv address individual]) model.linkEvents model.ipLog model.ipEvents :=
    reached.lower.lower.imp
      (fun staged => { staged with
        link := same ▸ publicStage_set_address (reached.lower.medium.symm.trans ethernet) staged.link address individual })
      (fun still => { still with
        link := same ▸ publicRel_set_address (reached.lower.medium.symm.trans ethernet) still.link address individual })
  exact { reached with
    lower := { reached.lower with
      lower
      ready := ⟨reached.lower.ready.linkDue, reached.lower.ready.linkClock, reached.lower.ready.ipClock⟩
      sources := { reached.lower.sources with }
      installed := reached.lower.installed.of_same (.refl _)
      called
      held := reached.lower.held.of_same
      arp := reached.lower.arp.station address individual }
    tcp := reached.tcp
    udp := { reached.udp with }
    crossed := { reached.crossed with lower := { reached.crossed.lower with lower := publicLower_kept lower } }
    linkLeft := reached.linkLeft.append_log }

/-- A call that makes no call of IP and takes no device may show one event of the Link rule. -/
theorem station_valid {after : p.State} {address : Std.Array U8 6#usize}
    (individual : _root_.Link.Eth.isGroup (macOf address) = false) (call : PublicCall p before after)
    (device : call.DeviceCalls []) (ip : call.IpSteps []) :
    call.Valid p model (model.withStation address individual) [.linkStep (setAddressEv address individual)] := by
  have follows : model.Follows [.linkStep (setAddressEv address individual)] (model.withStation address individual) := by
    constructor <;> first | rfl | exact (List.append_nil _).symm | exact UdpLedgerKept.refl _ | exact UdpRowsMade.same
  constructor
  case follows => exact follows
  case device => exact device
  case ipSteps => exact ⟨[], ip, .none follows (.settings (t := 0) (es := [_]) (by simp [setAddressEv, SettingAt]) rfl) rfl (.same rfl) rfl List.prefix_rfl rfl⟩
  case frames => rfl
  case bypass => intro _ held; cases List.mem_singleton.mp held
  all_goals exact fun _ held => nomatch held

/-- Every return of the stack's setter: its answer, the state it leaves, and the reached state
after it. The link's match picks the arm: Ethernet with an address `station_allowed` takes is the
first, every other case the second, so on Ethernet the second has no address or one it does not take. -/
theorem stack_set_hardware_addr_moves (reached : PublicReached p before model)
    {address : Option (Std.Array U8 6#usize)} {answer : Bool} {next : stackOn! p.link p.ip}
    (ran : Stack.set_hardware_addr p.link.mem p.ip.mem before.ifaceState.stack address = ok (answer, next)) :
    (∃ (station : Std.Array U8 6#usize) (valid : LinkEffect.isInvalidEthAddress .Ethernet station = false),
      address = some station ∧ before.ifaceState.stack.link.medium = .Ethernet ∧ answer = true ∧
      before.withStack next = EgressState.withStation before station ∧
      PublicReached p (before.withStack next) (model.withStation station (station_individual valid))) ∨
    ((answer = true ↔ before.ifaceState.stack.link.medium = .Ip ∧ address = none) ∧
      (before.ifaceState.stack.link.medium = .Ethernet →
        ∀ station, address = some station → LinkEffect.isInvalidEthAddress .Ethernet station = true) ∧
      before.withStack next = before ∧ PublicReached p (before.withStack next) model) := by
  have called := StackStep.keeps_linkCalled (.set_hardware_addr ran) reached.lower.called
  unfold Stack.set_hardware_addr at ran
  cases medium : before.ifaceState.stack.link.medium
  · cases address with
    | none =>
      rw [LinkHardware.set_hardware_addr_ethernet_none _ _ medium, Std.bind_ok] at ran
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inr ⟨by simp, by simp, rfl, reached⟩
    | some station =>
      cases valid : LinkEffect.isInvalidEthAddress .Ethernet station
      · rw [LinkHardware.set_hardware_addr_ethernet_valid _ _ _ medium valid, Std.bind_ok] at ran
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
        exact .inl ⟨station, valid, rfl, rfl, rfl, rfl,
          reached.withStation medium station (station_individual valid) called⟩
      · rw [LinkHardware.set_hardware_addr_ethernet_invalid _ _ _ medium valid, Std.bind_ok] at ran
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
        exact .inr ⟨by simp, fun _ _ same => Option.some.inj same ▸ valid, rfl, reached⟩
  · cases address with
    | none =>
      rw [LinkHardware.set_hardware_addr_ip_none _ _ medium, Std.bind_ok] at ran
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inr ⟨by simp, by simp, rfl, reached⟩
    | some station =>
      rw [LinkHardware.set_hardware_addr_ip_some _ _ _ medium, Std.bind_ok] at ran
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inr ⟨by simp, by simp, rfl, reached⟩

#print axioms PublicReached.withStation
#print axioms station_valid
#print axioms stack_set_hardware_addr_moves

end StackGlue.Poll
