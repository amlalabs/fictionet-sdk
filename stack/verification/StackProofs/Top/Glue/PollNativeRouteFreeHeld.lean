import IpLayer.Top.Fragment.Steps6
import StackProofs.Top.Glue.PollNativeGivesUp6
import StackProofs.Top.Glue.PollNativeRouteFreeAnswer

/-! # IP holds an IPv6 packet put together from fragments, on a host with no static route

The layer above takes it, refuses it, or lets it go (`HeldThen`). IP gives it up as the event that ends its reassembly
says (`Holds6`), and a refusal then is one of a packet that came whole. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerReassemble IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {s s' : StackDriven.IpState R MB} {l : List IpEvolvedEv}
  {h : List IpEv} {st st' : IpEvolvedState} {q' : Whole.State} {es : List IpNativeRoutedEv} {now : U64}
  {b : fictionet_interface_packets.ToIp (Slice U8)}

/-- **IP holds the packet put together**, and the layer above does with it what the form allows. -/
theorem IpNativeEvolvedAt.held_arrival (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (admitted : s.host.now.val ≤ callTime now) (actual : (ipTakes R MB).arrive s now b = ok (.Held, s'))
    (events : ∀ e ∈ es, Arrived6 (callNow now) e)
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q' }) (tells : Tells c₀ h [.below b] es)
    (holds : Holds6 (ipMem R MB) c₀ ⟨c, e4, e6, [], [], st.groups4, st.groups6⟩ (callNow now) {} s'
      { st with q := q' })
    (table : q'.six = st.q.six)
    (timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some (callNow now).val)
    (moved : s'.host.now = callNow now) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ fs, r.At (r.clock l now) fs ∧ OnTime r l fs (r.clock l now) (r.clock l now) ∧
      HeldThen (ipTakes R MB) r RfcFormIpReading.ipBackUp (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor) s' (l ++ fs)
        (h ++ [.below b]) now := by
  intro r
  obtain ⟨k, full, group, ev, above, up, free, here, made, taken, closed, gives, ⟨step, -⟩, shown, heldIs, reads,
    packet, left, host, release⟩ := holds.gives
  obtain ⟨entry, n, z, _, _, member, -, -, -, finished, -⟩ := id made
  have limits := (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws actual)).settled.limits
  have nowT : (callNow now).val = callTime now := callNow_val now
  have freeNow : free.host.now.val = callTime now := by rw [host, moved]; exact nowT
  have held : q'.six.held = q'.six.assigned.take (min 4 free.host.address_limits.2.val) := by
    rw [table, host, address_limits_eq limits]
    exact atSt.inv.six.held_assigned
  have inv := IpNativeEvolvedInv.of_routed left.inv held
  -- The arrival is on the record, up to the state that holds the packet.
  obtain ⟨fs, alike, ran, free4⟩ := runs_free events atSt.routes4Eq run
  have record := atSt.record.grow alike ran tells fun k' r' inside open_ => by
    by_cases same : k' = k
    · exact absurd (closed (k', r') inside same) open_
    · exact inv.sound k' r' (List.mem_filter.mpr ⟨inside, decide_eq_true same⟩)
  have fsAt : r.At (callTime now) fs := fun f inside stamp when =>
    (alike.timed (P := fun time => time = none ∨ time = some (callNow now).val) timed f inside).elim
      (fun none_ => by cases none_.symm.trans when)
      fun some_ => (Option.some.inj (some_.symm.trans when)).symm.trans nowT
  have late : r.latest (l ++ fs) ≤ callTime now := by
    rw [IpLayerTop.latest_append, ← atSt.now_eq]
    exact Nat.max_le.mpr ⟨admitted, IpLayerTop.latest_le_of_at r _ _ fsAt⟩
  have clocked : r.clock (l ++ fs) now = callTime now := Nat.max_eq_left late
  -- One step more, and IP is free again.
  have goes {ev : Whole.Ev} {ys : List IpEv} (ordinary : ¬ ev.Reconfig ∧ ¬ sendsOrRoutes ev)
      (step : IpNativeRoutedStep c₀ { st with q := q' } (.evolved (.normal ev)) { st with q := released q' k })
      (time : ipNativeRoutedTime c₀ (.evolved (.normal ev)) = none ∨
        ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some (callTime now))
      (tells : Tells c₀ (h ++ [.below b]) ys [.evolved (.normal ev)]) :=
    record.close (now := callNow now) (s' := free)
      (fun e inside => .inr ⟨ev, {}, none, ordinary, List.mem_singleton.mp inside⟩)
      (.snoc (log := []) (.nil rfl) step) tells left held (atSt.places.kept (by rw [host]; exact limits))
      (fun e inside => List.mem_singleton.mp inside ▸ time) (.inr ⟨freeNow, late⟩)
  replace gives : GivesUp6 (callNow now) k full group ev := gives
  have ordinary : ¬ ev.Reconfig ∧ ¬ sendsOrRoutes ev := by rcases gives with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨id, id⟩
  obtain ⟨below, untold, down, time, -⟩ := gives.shows (c₀ := c₀) (address := {})
  rw [nowT] at time
  obtain ⟨gs, _, given, givenAt, givenOnTime, groups4, groups6⟩ := goes ordinary step time (ys := [.up (.record above)])
    ⟨by rw [List.flatMap_singleton]; exact below, by rw [List.flatMap_singleton]; exact untold,
      by rw [List.flatMap_singleton]; exact shown ▸ .cons (readUp6_to_reading above up reads) .nil,
      by rw [List.flatMap_singleton]; exact down ▸ .nil⟩
  refine ⟨fs, by rw [atSt.clocked admitted]; exact fsAt, ?_, ?_, some above, heldIs, fun x same => ?_⟩
  · -- The log can end in time if it could, with the step that gives the packet up.
    rw [atSt.clocked admitted]
    have whole := ipNativeEvolved_onTime_of_runs atSt.runsInit atSt.record.sound
      (runs_append_list atSt.runsInit (ran.snoc step.1)) inv.heldNone
      (inv.owedFits (by rw [← atSt.mtu_eq_base, atSt.inv.cfgEq]))
      (at_append fsAt fun e inside stamp when => by
        rw [List.mem_singleton.mp inside] at when
        exact time.elim (fun none_ => by cases none_.symm.trans when)
          fun some_ => (Option.some.inj (some_.symm.trans when)).symm)
    intro recoverable
    obtain ⟨ext, own, from_, ends⟩ := whole recoverable
    refine ⟨.normal ev :: ext, fun e inside => ?_, fun e inside stamp when => ?_, by
      simpa only [List.append_assoc, List.singleton_append] using ends⟩
    · exact (List.mem_cons.mp inside).elim (fun is_ => is_ ▸ ⟨below, untold⟩) (own e)
    · rcases List.mem_cons.mp inside with rfl | rest
      · exact time.elim (fun none_ => by cases none_.symm.trans when)
          fun some_ => (Option.some.inj (some_.symm.trans when)).le
      · exact from_ e rest stamp when
  · obtain ⟨gs, _, gone, goneAt, goneOnTime, -⟩ := goes (ev := .releaseHeld (callTime now) k) (ys := [.released]) ⟨id, id⟩
      ⟨.normal id _ id ⟨here, entry, n, z, q'.paths, q'.pmtu4, member, finished,
        by simp [ipChoices, RfcFormIpReading.ipHostChoices], by simp [ipChoices, RfcFormIpReading.ipHostChoices],
        by simp [released, show q'.held = some k from here]⟩, IpEvolvedEv.noEnd4 rfl⟩ (.inr rfl) ⟨rfl, rfl, .nil, .nil⟩
    rw [clocked]
    exact ⟨free, gs, (release now).1, ⟨_, _, _, _, _, _, gone⟩, goneAt, goneOnTime⟩
  · cases same
    rw [clocked]
    refine ⟨⟨free, gs, (release now).1, ⟨_, _, _, _, _, _, given⟩, givenAt, givenOnTime⟩, fun why back => ?_⟩
    obtain ⟨kept, keeps, refuses⟩ := (release now).2 why back
    have handed := gives.handed taken step shown reads packet left.host
    obtain ⟨s'', es', refused, rel, at_, onTime⟩ := given.refused6 freeNow.le (by
      rw [groups4, groups6]
      exact handed.of_same fun _ =>
        (takenFor6_free given.routes6Eq _).trans (takenFor6_free (st := { st with q := q' }) atSt.routes6Eq _).symm) back
    rw [given.clocked freeNow.le] at at_ onTime
    refine ⟨kept, keeps, s'', gs ++ es', refuses.trans refused, ?_, at_append givenAt at_, fun recoverable => ?_⟩
    · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using rel
    · rw [← List.append_assoc]
      exact onTime (givenOnTime recoverable)

end StackGlue.Poll
