import IpLayer.Top.Form.Rfc
import IpLayer.Top.Rfc.NoticeReconfig
import IpLayer.Top.Rfc.ReportUnchanged
import StackProofs.Top.Driven.Call
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback

/-! # How many addresses and routes IP has places for

`IpPlaces six₀ ip`: IP's tables have the size they were made with, and it is the one the start `six₀`
names. A step keeps it when it keeps the limits of the tables (`IpPlaces.kept`), which every call of IP
does; `keeps_places` finds the call.
In the RFC state the number is the start's after any run (`ipNativeEvolvedRuns_places6`,
`ipNativeRoutedRuns_places6`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerTop FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IP has places for four addresses and eight routes of each family, as it was made, and the start
`six₀` names the four IPv6 addresses. -/
abbrev IpPlaces (six₀ : StartSix) (ip : StackDriven.IpState R MB) : Prop :=
  tableLimits ip.host = ((4#usize, 4#usize), (8#usize, 8#usize)) ∧ six₀.places = 4

/-- The IPv6 side of the stack's IP as it is made: no address, no router, places for 4 addresses
(`Limits::new`, `ADDRESSES`) and 4 reassemblies (`SLOTS`). -/
abbrev publicInitialSix : StartSix := ⟨RfcFormIpReading.ipSixOf 0#u128 [], 4, 4⟩

theorem IpPlaces.kept {six₀ : StartSix} {ip ip' : StackDriven.IpState R MB} (places : IpPlaces six₀ ip)
    (same : tableLimits ip'.host = tableLimits ip.host) : IpPlaces six₀ ip' :=
  ⟨same.trans places.1, places.2⟩

/-- Any IP with the limits it is made with has them, and one with fewer places for routes does not. -/
example (ip : StackDriven.IpState R MB) : IpPlaces publicInitialSix { ip with host := { ip.host with
    address_limits := (4#usize, 4#usize), route_limits := (8#usize, 8#usize) } } :=
  ⟨rfl, rfl⟩

example {six₀ : StartSix} (ip : StackDriven.IpState R MB) :
    ¬ IpPlaces six₀ { ip with host := { ip.host with route_limits := (8#usize, 4#usize) } } :=
  fun places => absurd (show (4 : Nat) = 8 from congrArg (·.2.2.val) places.1) (by decide)

/-- The limits of IP's tables are the same after a call of IP among the hypotheses. -/
macro "keeps_places" : tactic =>
  `(tactic| first
    | rfl
    | assumption
    | exact (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws (by assumption))).settled.limits
    | exact (SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws (by assumption))).settled.limits
    | exact (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws (by assumption)).mono fun _ _ => IpLayerTop.Wrapped.fitted)).settled.limits
    | exact (SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws (by assumption))).settled.limits
    | exact (SameFitted.of (IpLayerTop.unsent_reads StackDriven.ipMem_laws (by assumption))).settled.limits
    | exact (SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws (by assumption))).settled.limits
    | exact (SameSettled.of (IpLayerTop.refused_reads StackDriven.ipMem_laws (by assumption))).limits
    | exact (SameSettled.of (IpLayerTop.release_reads StackDriven.ipMem_laws (by assumption))).limits
    | exact (SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws (by assumption))).settled.limits
    | exact (SameFitted.of (IpLayerTop.set_acquiring4_reads StackDriven.ipMem_laws (by assumption))).settled.limits
    | exact (SameFitted.of_reads fun _ => IpLayerTop.unblocked_reads (by assumption)).settled.limits
    | exact (SameFitted.of (IpLayerTop.lower_progress_reads StackDriven.ipMem_laws (by assumption))).settled.limits
    | exact (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws (by assumption))).settled.limits
    | exact (SameFitted.of (IpLayerTop.apply6_reads StackDriven.ipMem_laws (by assumption))).settled.limits)

/-- IP has the start's places: of a relation at the state before the call, kept by the call. Each
relation adds its own rule. -/
syntax "ip_places" : tactic

macro_rules
  | `(tactic| ip_places) => `(tactic| first
    | assumption
    | exact IpPlaces.kept (by assumption) (by keeps_places))

theorem ipEvolvedStep_places6 {c₀ : Config} {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (step : IpEvolvedStep c₀ st ev st') : st'.places6 = st.places6 := by
  cases ev with
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := step; rfl
    | group => obtain ⟨_, _, _, rfl⟩ := step; rfl
    | timeout => obtain ⟨_, _, rfl⟩ := step; rfl
  | _ => simp only [IpEvolvedStep, TableByReport, IpEvolvedMove, IpEvolvedMoveIds4] at step; grind

theorem ipNativeRoutedStep_places6 {c₀ : Config} {st st' : IpEvolvedState} {ev : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st ev st') : st'.places6 = st.places6 := by
  cases ev with
  | evolved ev => exact ipEvolvedStep_places6 step.1
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; rfl
  | routedRedirect4 now k => cases k <;> simp only [IpNativeRoutedStep, RoutedOver] at step <;> grind

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {st : IpEvolvedState}

private theorem runs_places6 {Ev : Type} {Step : IpEvolvedState → Ev → IpEvolvedState → Prop}
    (keeps : ∀ {a b e}, Step a e b → b.places6 = a.places6) {l : List Ev}
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) Step l st) :
    st.places6 = six₀.places := by
  induction runs with
  | nil start => exact start.1.2.2.2.2.2
  | snoc _ step ih => exact (keeps step).trans ih

theorem ipNativeEvolvedRuns_places6 {l : List IpEvolvedEv}
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st) :
    st.places6 = six₀.places :=
  runs_places6 ipEvolvedStep_places6 runs

theorem ipNativeRoutedRuns_places6 {l : List IpNativeRoutedEv}
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l st) :
    st.places6 = six₀.places :=
  runs_places6 ipNativeRoutedStep_places6 runs

/-- The table IP holds after a report, `v` with as many of its addresses reported unique as IP has
places for (`cap`), is the one the report makes. -/
theorem IpPlaces.reported {ip : StackDriven.IpState R MB} {v : Whole.Six} {ev : Whole.Ev} {cap : Nat}
    (places : IpPlaces six₀ ip) (start : st.places6 = six₀.places)
    (has : cap = min 4 ip.host.address_limits.2.val) (made : v = sixAfterReport st.q.six ev)
    (differs : v ≠ st.q.six) :
    SixAfterReport st.places6 st.q.six ev { v with held := v.assigned.take cap } := by
  subst made
  have six : ip.host.address_limits.2 = 4#usize := congrArg (·.1.2) places.1
  exact ⟨differs, by rw [start, places.2, has, six]; rfl⟩

/-- A router other than the one held is another table. -/
theorem router_differs {six : Whole.Six} {old new : U128}
    (held : six.router = IpLayerSend.routerOf old) (differs : old ≠ new) :
    { six with router := IpLayerSend.routerOf new } ≠ six := fun same =>
  differs (routerOf_inj ((congrArg Whole.Six.router same).trans held)).symm

/-- A report after which IP's table is another one makes another table. -/
theorem report_differs {six : Whole.Six} {s s' : StackDriven.IpState R MB} {now : U64}
    {r_ : fictionet_interface_packets.AddressReport} (small : s.host.six.len.val ≤ 8)
    (reads : six.configured = IpLayerSend.configuredOf s.host.six)
    (run : (StackDriven.Prepare.ipTakes R MB).arrive s now (.Address r_) = ok (.Done, s'))
    (moved : s'.host.six ≠ s.host.six) :
    six.report (RfcFormIpReading.ipAddressReportOf r_) ≠ six := fun same =>
  moved (arrive_address_unchanged _ small reads run (congrArg Whole.Six.configured same))

end StackGlue.Poll
