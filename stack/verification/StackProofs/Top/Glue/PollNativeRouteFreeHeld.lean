import IpLayer.Top.Fragment.Steps6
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

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {s s' : StackDriven.IpState R MB} {l : List IpEvolvedEv}
  {h : List IpEv} {st st' : IpEvolvedState} {q' : Whole.State} {es : List IpNativeRoutedEv} {now : U64}
  {b : fictionet_interface_packets.ToIp (Slice U8)}

/-- A datagram that the end of a reassembly gives to a transport is one the host accepts. -/
theorem accepted_of_completed {t : Nat} {k : Key} {full : List UInt8} {group : Bool} {ev : Whole.Ev} {up : Whole.Up}
    (gives : (∃ out, ev = .completeReasm6 k full group out) ∨
      ∃ out act, ev = .completeReasmIcmp6 t k full group out act [])
    (step : IpNativeRoutedStep c₀ st (.evolved (.normal ev)) st')
    (shown : ipNativeRoutedUp c₀ (.evolved (.normal ev)) = [up]) {protocol : U8}
    {d : fictionet_interface_datagrams.Datagram (Slice U8)} (reads : ReadUp6 (.Upward (.Transport protocol d)) up) :
    ∃ protocol position, Accepted6 (st.hostConfig c₀) full protocol position := by
  obtain ⟨⟨-, _, host, -⟩, -⟩ := step.1
  rcases gives with ⟨out, rfl⟩ | ⟨out, act, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, recv, _⟩ := (Whole.hostStep_iff id).1 host
    cases out with
    | transport protocol record =>
      obtain ⟨position, accepted, _⟩ := recv
      exact ⟨protocol, position, accepted⟩
    | none => cases shown
    | error _ _ => cases shown; exact reads.elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, recv, _⟩ := (Whole.hostStep_iff id).1 host
    cases out with
    | transport _ _ => cases act <;> first | exact recv.elim | cases recv
    | none => cases shown
    | error _ _ => cases shown; exact reads.elim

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
  obtain ⟨k, full, group, ev, above, up, free, here, made, closed, gives, ⟨step, -⟩, shown, heldIs, reads, packet, left,
    host, release⟩ := holds.gives
  obtain ⟨entry, n, z, _, _, member, -, -, -, finished, -⟩ := id made
  have limits := (ip_arrive_keeps_six_fit actual).2.1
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
  have goes {ev : Whole.Ev} {ys : List IpEv} (ordinary : ¬ ev.Reconfig)
      (step : IpNativeRoutedStep c₀ { st with q := q' } (.evolved (.normal ev)) { st with q := released q' k })
      (time : ipNativeRoutedTime c₀ (.evolved (.normal ev)) = none ∨
        ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some (callTime now))
      (tells : Tells c₀ (h ++ [.below b]) ys [.evolved (.normal ev)]) :=
    record.close (now := callNow now) (s' := free)
      (fun e inside => .inr ⟨ev, {}, none, ordinary, List.mem_singleton.mp inside⟩)
      (.snoc (log := []) (.nil rfl) step) tells left held (atSt.places.kept (by rw [host]; exact limits))
      (fun e inside => List.mem_singleton.mp inside ▸ time) (.inr ⟨freeNow, late⟩)
  have shows : ¬ ev.Reconfig ∧ ipNativeRoutedBelow c₀ (.evolved (.normal ev)) = [] ∧
      ipNativeRoutedAbove c₀ (.evolved (.normal ev)) = [] ∧ ipNativeRoutedDown c₀ (.evolved (.normal ev)) = [] ∧
      (ipNativeRoutedTime c₀ (.evolved (.normal ev)) = none ∨
        ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some (callTime now)) := by
    rcases gives with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨id, rfl, rfl, rfl, .inl rfl⟩
    · exact ⟨id, rfl, rfl, rfl, .inr (congrArg some nowT)⟩
  obtain ⟨ordinary, below, untold, down, time⟩ := shows
  obtain ⟨gs, _, given, givenAt, givenOnTime, groups4, groups6⟩ := goes ordinary step time (ys := [.up (.record above)])
    ⟨by rw [List.flatMap_singleton]; exact below, by rw [List.flatMap_singleton]; exact untold,
      by rw [List.flatMap_singleton]; exact shown ▸ .cons (readUp6_to_reading above up reads) .nil,
      by rw [List.flatMap_singleton]; exact down ▸ .nil⟩
  refine ⟨fs, by rw [atSt.clocked admitted]; exact fsAt, ?_, ?_, some above, heldIs, fun x same => ?_⟩
  · -- The log can end in time if it could, with the step that gives the packet up.
    rw [atSt.clocked admitted]
    have whole := ipNativeEvolved_onTime_of_runs atSt.runsInit atSt.record.sound
      (runs_append_list atSt.runsInit (ran.snoc step.1)) inv.heldNone
      (fun f owed => by rw [← atSt.mtu_eq_base, atSt.inv.cfgEq]; exact inv.owedWire f owed)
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
  · obtain ⟨gs, _, gone, goneAt, goneOnTime, -⟩ := goes (ev := .releaseHeld (callTime now) k) (ys := [.released]) id
      ⟨.normal id _ id ⟨here, entry, n, z, q'.paths, q'.pmtu4, member, finished,
        by simp [ipChoices, RfcFormIpReading.ipHostChoices], by simp [ipChoices, RfcFormIpReading.ipHostChoices],
        by simp [released, show q'.held = some k from here]⟩, IpEvolvedEv.noEnd4 rfl⟩ (.inr rfl) ⟨rfl, rfl, .nil, .nil⟩
    rw [clocked]
    exact ⟨free, gs, (release now).1, ⟨_, _, _, _, _, _, gone⟩, goneAt, goneOnTime⟩
  · cases same
    rw [clocked]
    refine ⟨⟨free, gs, (release now).1, ⟨_, _, _, _, _, _, given⟩, givenAt, givenOnTime⟩, fun why back => ?_⟩
    obtain ⟨kept, keeps, refuses⟩ := (release now).2 why back
    have handed : Handed6 (hostOf c e4 e6 st.groups4 st.groups6) above := by
      refine ⟨by cases above with | Upward record => exact ⟨record, rfl⟩ | ProbeDue => exact reads.elim,
        fun protocol d is_ => ?_⟩
      subst is_
      obtain ⟨protocol, position, accepted⟩ := accepted_of_completed gives step shown reads
      rw [(packet _ d rfl).1]
      exact ⟨⟨protocol, position, left.host ▸ accepted⟩, made.short accepted.1⟩
    obtain ⟨s'', es', refused, rel, at_, onTime⟩ := given.refused6 now (by rw [groups4, groups6]; exact handed)
      (fun _ _ _ => freeNow.ge) back
    rw [given.clocked freeNow.le] at at_ onTime
    refine ⟨kept, keeps, s'', gs ++ es', refuses.trans refused, ?_, at_append givenAt at_, fun recoverable => ?_⟩
    · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using rel
    · rw [← List.append_assoc]
      exact onTime (givenOnTime recoverable)

#print axioms accepted_of_completed
#print axioms IpNativeEvolvedAt.held_arrival

end StackGlue.Poll
