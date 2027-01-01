import IpLayer.Top.HeaderReady
import StackProofs.Lemmas.SampleRoom
import StackProofs.Top.Control.Without6
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderWitness
import StackProofs.Top.Glue.PollReturnsConfigure
import StackProofs.Top.Glue.PollReturnsGroups
import StackProofs.Top.Glue.PollReturnsIp
import StackProofs.Top.Glue.PollNativeUnifiedIpAnyIp
import StackProofs.Top.Glue.PollNativeUnifiedIpHeader
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting
import StackProofs.Top.Glue.PollNativeUnifiedIpTimeoutSet

/-! # The calls from above on a new interface, and records no such call leaves

On a new interface each call returns, and every event of the record behind it is explained. And the rules refuse
a host that takes a timeout of zero, says that it joined a group and has none, or changes its configuration
or `any_ip` by a clock that is not its own. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerTop
open Machines Machines.Calls
open StackAccept
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll


/-- Every event of the record is explained, from the state the constructor made. -/
private def Explains (c₀ : Config) (ctor : Whole.State → Prop) (l : List IpNativeRoutedEv) : Prop :=
  ∃ st, ControlRun c₀ (ipEvolvedStart c₀ [] [] [] publicInitialSix ctor) l st

/-- The stack of a new interface, on a link that takes the requests of a configuration. -/
private theorem new_stack : ∃ (s : stackOn! _root_.Link.Calls.LinkMemory.owned .owned) (c₀ : Config) (ctor : Whole.State → Prop),
    (∃ Takes, LinkRequestsRun s.last_now Takes ∧ Takes s.link) ∧
    IpNativeUnifiedRel c₀ [] [] [] publicInitialSix ctor s.ip [] [] := by
  let sources : fictionet_layer_link.Sources :=
    { nd := { seed := Std.Array.repeat 32#usize 0#u8 }, dad := { seed := Std.Array.repeat 32#usize 0#u8 } }
  obtain ⟨driver, s, capable, made, -⟩ := standard_bare_ip_interface_witness StackEffect.sampleOwned_room StackEffect.sampleIp_room sources
    { seed := Std.Array.repeat 32#usize 0#u8 } { seed := Std.Array.repeat 32#usize 0#u8 } { micros := 0#u64 }
  obtain ⟨_, _, -, -, -, -, -, -, rel⟩ :=
    ipNativeUnifiedRel_start_of_iface_new driver none sources _ _ () () _ s made
  obtain ⟨cfg, _, _, ⟨_, _, _, reads, linked, -⟩, -, moved, -, -, related, _, silent⟩ := made_link_pack_of_iface_new made
  obtain rfl := Library.ok_inj (capable.symm.trans reads)
  have bare : s.stack.link.medium = .Ip := (congrArg (·.1) (Option.some.inj (Library.ok_inj linked))).symm
  have link := silent.rel
  rw [related, bare, ← moved] at link
  exact ⟨s.stack, _, _, ⟨_, linkRequestsRun_bareIp cfg _, _, _, link.1⟩, rel⟩

/-- A timeout of one second is taken. -/
theorem timeout_on_new_stack : ∃ (s out : stackOn! _root_.Link.Calls.LinkMemory.owned .owned) (c₀ : Config) (ctor : Whole.State → Prop) (ms : U64),
    Stack.set_reassembly_timeout _root_.Link.Calls.LinkMemory.owned.mem IpMemory.owned.mem s ⟨1#u64, 0#u32, by decide⟩ = ok (true, out) ∧
      Explains c₀ ctor [.evolved (.setting (.timeout ms true))] := by
  obtain ⟨s, c₀, ctor, -, rel⟩ := new_stack
  obtain ⟨answer, out, run⟩ := StackEffect.set_reassembly_timeout_returns s ⟨1#u64, 0#u32, by decide⟩
  have value : (StackEffect.millis ⟨1#u64, 0#u32, by decide⟩).val = 1000 := by
    rw [StackEffect.millis_val, U64.max_eq]; decide
  rcases StackEffect.set_reassembly_timeout_cases run with ⟨rfl, -, -⟩ | ⟨-, refused, -⟩
  · have next := ipNativeUnifiedRel_timeout rel run
    exact ⟨s, out, c₀, ctor, _, run, (next.controlled (covered_without6 next.kept next.crossed rfl))⟩
  · simp only [value, RfcFormIpReading.reassemblyTimeoutOk, decide_eq_false_iff_not] at refused
    scalar_tac

/-- A group call returns. -/
theorem group_on_new_stack (call : MulticastCall) : ∃ (s out : stackOn! _root_.Link.Calls.LinkMemory.owned .owned) (c₀ : Config)
    (ctor : Whole.State → Prop) (answer : Bool), call.run s = ok (answer, out) ∧
      ∃ change : IpGroupCall, change.call = call ∧ change.answer = answer ∧
        Explains c₀ ctor [.evolved (.setting (.group change))] := by
  obtain ⟨s, c₀, ctor, -, rel⟩ := new_stack
  obtain ⟨_, _, _, _, _, _, atSt⟩ := id rel
  obtain ⟨answer, out, run, -⟩ := group_call_returns atSt.reports call
  obtain ⟨change, asked, answered, next⟩ := ipNativeUnifiedRel_group rel run
  exact ⟨s, out, c₀, ctor, answer, run, change, asked, answered, (next.controlled (covered_without6 next.kept next.crossed rfl))⟩

/-- `any_ip` is set. -/
theorem any_ip_on_new_stack (on : Bool) : ∃ (s out : stackOn! _root_.Link.Calls.LinkMemory.owned .owned) (c₀ : Config) (ctor : Whole.State → Prop),
    Stack.set_any_ip _root_.Link.Calls.LinkMemory.owned.mem IpMemory.owned.mem s on = ok out ∧
      ∃ reading : IpAnyIpReading, Explains c₀ ctor [.evolved (.setting (.anyIp on reading))] := by
  obtain ⟨s, c₀, ctor, -, rel⟩ := new_stack
  obtain ⟨out, run⟩ := stack_set_any_ip_returns rel.tablesRead on
  obtain ⟨reading, -, next⟩ := ipNativeUnifiedRel_any_ip rel run
  exact ⟨s, out, c₀, ctor, run, reading, next.controlled (covered_without6 next.kept next.crossed rfl)⟩

/-- The configuration with 10.0.0.1/24 alone is taken. -/
theorem configured_on_new_stack : ∃ (s out : stackOn! _root_.Link.Calls.LinkMemory.owned .owned) (c₀ : Config) (ctor : Whole.State → Prop)
    (addrs6 : Std.Array Cidr6 8#usize), Stack.configure _root_.Link.Calls.LinkMemory.owned.mem IpMemory.owned.mem s orderWitnessAddrs4 1#usize addrs6 0#usize
        fictionet_layer_ip.given.Routing.NONE = ok (true, out) ∧
      ∃ keep4 keep6, Explains c₀ ctor ((commitEvents s out keep4 keep6).map .evolved) := by
  obtain ⟨s, c₀, ctor, ⟨_, runs, takes⟩, rel⟩ := new_stack
  obtain ⟨⟨applied, out⟩, run⟩ := stack_configure_returns runs takes
    rel.tablesRead.configReady orderWitnessAddrs4 1#usize
    (Std.Array.repeat 8#usize ⟨0#u128, 0#u8⟩) 0#usize fictionet_layer_ip.given.Routing.NONE
  obtain rfl := orderWitness_stack_configure_accepts run
  obtain ⟨keep4, keep6, next, -⟩ := ipNativeUnifiedRel_configure_commit rel run
  exact ⟨s, out, c₀, ctor, _, run, keep4, keep6,
    (next.controlled (covered_without6 next.kept next.crossed rfl))⟩

/-- An IPv4 datagram with an IPv6 source is refused, and the record reads the request and the answer. -/
theorem never_on_new_stack (now : U64) (rq : IpSend U32 fictionet_interface_datagrams.Leading) (d : Std.Array U8 4#usize)
    (a : Std.Array U8 16#usize) (destination : rq.destination = .V4 d) (source : rq.source = .V6 a) :
    ∃ (s : stackOn! _root_.Link.Calls.LinkMemory.owned .owned) (c₀ : Config) (ctor : Whole.State → Prop) (l : List IpNativeRoutedEv),
      Host.header_for (ipMem IpMemory.owned) s.ip.host rq = ok (.Never .Arguments) ∧
      Kept (ipNativeRoutedRfc c₀ [] [] [] publicInitialSix) RfcFormIpReading.ipReading l
        [.above (.request rq), .up (.never .Arguments)] ∧
      Explains c₀ ctor l := by
  obtain ⟨s, c₀, ctor, -, rel⟩ := new_stack
  have refused := (IpEffect.header_for_effect (ipMem IpMemory.owned) s.ip.host rq _).mpr (.mixed destination source)
  obtain ⟨l, ⟨next, -⟩, -⟩ := IpNativeUnifiedRel.header_never (apart := True) ⟨rel, .refl⟩ (header_ready.mpr ⟨refused, rfl⟩) now
  exact ⟨s, c₀, ctor, l, refused, next.kept, (next.controlled (covered_without6 next.kept next.crossed rfl))⟩

/-! ## Records the rules refuse -/

/-- The one step of a record of one event. -/
private theorem step_of_one {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (run : ControlRun c₀ (· = st) [e] st') : IpNativeRoutedStep c₀ st e st' := by
  generalize one : [_] = log at run
  cases run with
  | nil => cases one
  | next before step _ _ _ =>
    obtain ⟨empty, last⟩ := List.append_inj' (show [] ++ [_] = _ ++ [_] from one) rfl
    cases last
    cases before with
    | nil made => subst made; exact step
    | next => exact absurd empty.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))

variable {c₀ : Config} {st st' : IpEvolvedState}

/-- A timeout of zero is not taken. -/
theorem zero_timeout_refused : ¬ ControlRun c₀ (· = st) [.evolved (.setting (.timeout 0#u64 true))] st' := by
  intro run
  obtain ⟨answer, -⟩ := IpSettingStep.timeout_iff.mp (step_of_one run).1
  exact absurd answer (by decide)

private theorem joined_has {reportable : Prop} {group : U32} {room : Nat} {leaving old : List U32} :
    ¬ GroupJoin reportable group room leaving old true [] := by
  generalize none_ : ([] : List U32) = groups
  rintro (_ | _ | ⟨-, held⟩ | _)
  · subst none_; cases held
  · exact absurd none_.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))

/-- A host that joined a group has it. -/
theorem join_without_group_refused {change : IpGroupCall} {group : U32} (call : change.call = .join4 group)
    (yes : change.answer = true) (none_ : change.groups4 = []) :
    ¬ ControlRun c₀ (· = st) [.evolved (.setting (.group change))] st' := by
  intro run
  obtain ⟨tables, -⟩ := (step_of_one run).1
  rw [call, yes] at tables
  obtain ⟨joined, -⟩ := tables
  generalize change.groups4 = groups at joined none_
  subst none_
  exact joined_has joined

/-- `any_ip` is set at the clock of the host. -/
theorem any_ip_at_other_clock_refused {on : Bool} {reading : IpAnyIpReading} (other : reading.stored.val ≠ st.q.aged) :
    ¬ ControlRun c₀ (· = st) [.evolved (.setting (.anyIp on reading))] st' :=
  fun run => other (step_of_one run).1.1.clock

/-- A configuration is taken at the clock of the host. -/
theorem configured_at_other_clock_refused {change : IpCommit} (other : change.stored.val ≠ st.q.aged) :
    ¬ ControlRun c₀ (· = st) [.evolved (.commit change)] st' :=
  fun run => other (step_of_one run).1.1.clock

end StackGlue.Poll
