import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollNativeRouteFreeSteps
import StackProofs.Top.Glue.PollNativeRoutedLiftExpire

/-! # The steps of an IPv6 arrival go on the record, on a host with no static route

`OnRecord`: the steps `l` lead to the state `st` of the rules, and show what the calls `h` say. `OnRecord.close` puts the
steps of an arrival after them, with the clock's own step when the call moved it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {s s' : StackDriven.IpState R MB} {l : List IpEvolvedEv}
  {h xs : List IpEv} {st : IpEvolvedState} {q' : Whole.State} {es : List IpNativeRoutedEv} {now : U64}

/-- The steps `es` show what the calls `xs` say, after the calls `h`. -/
structure Tells (c₀ : Config) (h xs : List IpEv) (es : List IpNativeRoutedEv) : Prop where
  below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs
  above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs
  up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀))
  down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀))

/-- The record of a host with no static route, whose settings are `c` and `e4`. The state may be one within a call. -/
structure OnRecord (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (ctor : Whole.State → Prop) (c : Config) (e4 : List Cidr4) (l : List IpEvolvedEv) (h : List IpEv)
    (st : IpEvolvedState) : Prop where
  settings : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addresses4 : st.addrs4 = e4
  routes4 : st.routes4 = []
  routes6 : st.routes6 = []
  runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st
  kept : Kept (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h
  sound : ∀ k r, (k, r) ∈ st.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r

theorem OnRecord.runsInit (record : OnRecord c₀ e4₀ g4 g6 six₀ ctor c e4 l h st) :
    IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_start_imp (fun _ start => ⟨start.1, start.2.1, start.2.2.1, start.2.2.2.1, start.2.2.2.2.1, start.2.2.2.2.2.1,
    trivial⟩) record.runs

theorem IpNativeEvolvedAt.record (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st) :
    OnRecord c₀ e4₀ g4 g6 six₀ ctor c e4 l h st where
  settings := atSt.cfgBase
  addresses4 := atSt.addrs4Eq
  routes4 := atSt.routes4Eq
  routes6 := atSt.routes6Eq
  runs := atSt.runs
  kept := atSt.kept
  sound := fun k r member _ => atSt.inv.sound k r member

/-- The two states as IP's own theorems read them. -/
theorem IpNativeEvolvedAt.routedAt (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st) :
    RoutedAt (ipMem R MB) c₀ ⟨c, e4, e6, [], [], st.groups4, st.groups6⟩ s st := by
  refine atSt.inv.at_ atSt.v6_entries ?_ atSt.hostConfig_eq (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq
    atSt.routes6Eq (.inl rfl) (.of_empty _)
  rintro ⟨k, r⟩ member ⟨n, z, finished⟩
  have held := (ipNativeEvolvedRuns_specInv atSt.runsInit).2 k r n z member finished
  rw [atSt.inv.heldNone] at held
  cases held

/-- The steps `es` on the record, up to a state that may be within the call. -/
theorem OnRecord.grow (record : OnRecord c₀ e4₀ g4 g6 six₀ ctor c e4 l h st) {fs : List IpEvolvedEv}
    (alike : Alike c₀ es fs) (run : Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) fs { st with q := q' })
    (tells : Tells c₀ h xs es)
    (sound : ∀ k r, (k, r) ∈ q'.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r) :
    OnRecord c₀ e4₀ g4 g6 six₀ ctor c e4 (l ++ fs) (h ++ xs) { st with q := q' } where
  settings := record.settings
  addresses4 := record.addresses4
  routes4 := record.routes4
  routes6 := record.routes6
  runs := runs_append_list record.runs run
  kept := kept_native_evolved_append (runs_append_list record.runsInit run) record.kept
    (alike.below.trans tells.below) (alike.above.trans tells.above) (alike.up ▸ tells.up) (alike.down ▸ tells.down)
  sound

/-- What holds of the times of the events `es` holds of those of `fs`. -/
theorem Alike.timed {fs : List IpEvolvedEv} (alike : Alike c₀ es fs) {P : Option Nat → Prop}
    (each : ∀ e ∈ es, P (ipNativeRoutedTime c₀ e)) : ∀ f ∈ fs, P (ipEvolvedTime c₀ f) := by
  intro f inside
  have there := List.mem_map_of_mem (f := ipEvolvedTime c₀) inside
  rw [alike.time] at there
  obtain ⟨e, member, same⟩ := List.mem_map.mp there
  exact same ▸ each e member

/-- **The steps `es` of an arrival go on the record**, and the clock's own after them when the call moved it to `t`.
Without that no step has a time. -/
theorem OnRecord.close (record : OnRecord c₀ e4₀ g4 g6 six₀ ctor c e4 l h st) {t : Nat}
    (events : ∀ e ∈ es, Arrived6 now e)
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q' }) (tells : Tells c₀ h xs es)
    (left : RoutedAt (ipMem R MB) c₀ ⟨c, e4, e6, [], [], st.groups4, st.groups6⟩ s' { st with q := q' })
    (held : q'.six.held = q'.six.assigned.take (min 4 s'.host.address_limits.2.val)) (places : IpPlaces six₀ s')
    (timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t)
    (clock : let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
      (q'.aged = s'.host.now.val ∧ s'.host.now.val = r.latest l ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨
        (s'.host.now.val = t ∧ r.latest l ≤ t)) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ fs st', IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s' (l ++ fs) (h ++ xs) st' ∧
      r.At t fs ∧ OnTime r l fs t t ∧ st'.groups4 = st.groups4 ∧ st'.groups6 = st.groups6 := by
  intro r
  obtain ⟨fs, alike, run, -⟩ := runs_free events record.routes4 run
  have inv := IpNativeEvolvedInv.of_routed left.inv held
  have grown := record.grow alike run tells fun k r member _ => inv.sound k r member
  have at_ : r.At t fs := fun f inside stamp when =>
    (alike.timed (P := fun time => time = none ∨ time = some t) timed f inside).elim
      (fun none_ => by cases none_.symm.trans when) fun some_ => (Option.some.inj (some_.symm.trans when)).symm
  have latest : r.latest (l ++ fs) = max (r.latest l) (r.latest fs) := IpLayerTop.latest_append _ _ _
  obtain ⟨late, sync⟩ : r.latest (l ++ fs) ≤ s'.host.now.val ∧
      ((q'.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ fs)) ∨ s'.host.now.val = t) := by
    rcases clock with ⟨aged, same, untimed⟩ | ⟨moved, before⟩
    · have none_ : r.latest fs = 0 := Nat.le_zero.mp (IpLayerTop.latest_le_of_at r 0 fs fun f inside stamp when => by
        cases (alike.timed (P := (· = none)) untimed f inside).symm.trans when)
      rw [none_, Nat.max_zero, ← same] at latest
      exact ⟨latest.le, .inl ⟨aged, latest.symm⟩⟩
    · exact ⟨by rw [latest, moved]; exact Nat.max_le.mpr ⟨before, IpLayerTop.latest_le_of_at r t fs at_⟩, .inr moved⟩
  exact ipNativeEvolved_close_le record.runsInit record.sound record.settings record.addresses4 record.routes4
    record.routes6 grown.runs inv left.stored grown.kept late at_ sync places

#print axioms IpNativeEvolvedAt.routedAt
#print axioms OnRecord.grow
#print axioms OnRecord.close

end StackGlue.Poll
