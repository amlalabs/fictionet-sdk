import LinkLayer.Top.Install
import LinkLayer.Top.Learned
import LinkLayer.Top.LookupsKept
import LinkLayer.Top.TellsNone

/-! # The calls that set Link have it owe IP no report of an address

`ToldAll s`: on Ethernet, `s` has no report queued for IP that an address is assigned. Every setting keeps that: an
address a program gives is under test first, and one it takes back is not reported. An anycast address is assigned
at once, so `ToldAll.request` is of a request for none (`Plain`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State}

/-- Link on Ethernet, with nothing left to tell IP of an assigned address. -/
structure ToldAll (link : lm.State) : Prop where
  called : LinkCalled .DEFAULT False link
  ethernet : link.medium = .Ethernet
  none_owed : ∀ address, ¬ AssignedOwed link address

/-- The request gives an address back, or asks for one that is no anycast address. -/
def Plain (asked : fictionet_interface_packets.AddressRequest) : Prop :=
  ∀ address anycast preferred valid, asked = .Install address anycast preferred valid → anycast = false

namespace ToldAll

theorem address4 {asked} (told : ToldAll a) (ran : Link.address4 lm.mem a asked = ok b) : ToldAll b :=
  have keeps := address4_keeps_parts lm.mem ran
  ⟨told.called.address4 ran, (keeps.medium (by decide)).trans told.ethernet,
    fun address owed => told.none_owed address (show _ ∈ toldUp a from told_of_keeps keeps ▸ owed)⟩

theorem set_ipv4_broadcasts {addresses} (told : ToldAll a) (ran : Link.set_ipv4_broadcasts lm.mem a addresses = ok b) :
    ToldAll b := by
  have called := told.called.set_ipv4_broadcasts ran
  rw [set_ipv4_broadcasts_frame ran] at called ⊢
  exact ⟨called, told.ethernet, told.none_owed⟩

theorem request {asked} {now : U64} (told : ToldAll a) (plain : Plain asked)
    (ran : discovery.Link.request lm.mem a now asked = ok b) : ToldAll b := by
  refine ⟨told.called.request ran, mediumKeeper.step told.ethernet (request_step_kept ran), fun address => ?_⟩
  obtain ⟨_, again, rows⟩ := told.called.requested now asked
  obtain rfl := Library.ok_inj (ran.symm.trans again)
  suffices same : toldUp b = toldUp a by unfold AssignedOwed; rw [same]; exact told.none_owed address
  cases asked with
  | Withdraw => exact told_of rows.up
  | Install _ anycast preferred valid =>
    obtain rfl := plain _ _ _ _ rfl
    cases preferred <;> cases valid
    case none.none =>
      rcases rows.told with ⟨-, -, same⟩ | ⟨-, same⟩
      · rw [same, told.ethernet]; exact tells_nil a
      · exact same
    all_goals exact congrArg toldUp rows

theorem set_receive_limit {limit} (told : ToldAll a) (ran : Link.set_receive_limit lm.mem a limit = ok b) : ToldAll b := by
  have called := told.called.set_receive_limit ran
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem a limit).symm.trans ran)
  exact ⟨called, told.ethernet, told.none_owed⟩

theorem set_hardware_addr {address taken} (told : ToldAll a)
    (ran : Link.set_hardware_addr lm.mem a address = ok (taken, b)) : ToldAll b := by
  have called := told.called.set_hardware_addr ran
  rw [LinkHardware.set_hardware_addr_spec, ok.injEq] at ran
  split at ran
  · split at ran <;> cases ran <;> exact ⟨called, told.ethernet, told.none_owed⟩
  all_goals cases ran; exact told

theorem learned {address : U32} {mac : Std.Array U8 6#usize} {now : U64} (told : ToldAll a)
    (called : LinkCalled .DEFAULT False b) (learned : LinkLearn.Learned a now address mac b) : ToldAll b := by
  rw [learned.rest] at called ⊢
  exact ⟨called, told.ethernet, told.none_owed⟩

end ToldAll

end LinkLayerTop
