import StackProofs.Top.Glue.PollNativeAccounted6
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalControl
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6FragmentClose
import StackProofs.Top.Glue.PollNativeUnifiedIpRefusedV6

/-! # IP holds an IPv6 packet put together from fragments

The layer above takes it, refuses it, or lets it go (`HeldThen`). IP gives it up as the event that ends its
reassembly says (`Holds6`), and a refusal then is one of a packet that came whole. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s s' : StackDriven.IpState R MB} {l₀ l es : List IpNativeRoutedEv} {h xs : List IpEv} {st st' : IpEvolvedState}
  {q' : Whole.State} {ev : Whole.Ev} {address : TakenAddress} {k : Key} {full : List UInt8} {group : Bool} {t : U64}
  {up : Whole.Up} {above : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))}

/-- The end of a reassembly that gives a packet to the layer above. -/
def GivesUp6 (t : U64) (k : Key) (full : List UInt8) (group : Bool) (ev : Whole.Ev) : Prop :=
  (∃ out, ev = .completeReasm6 k full group out) ∨ ∃ out act, ev = .completeReasmIcmp6 t.val k full group out act []

/-- It shows nothing but that packet. -/
theorem GivesUp6.shows (gives : GivesUp6 t k full group ev) :
    ipNativeRoutedBelow c₀ (routedEv ev t address none) = [] ∧ ipNativeRoutedAbove c₀ (routedEv ev t address none) = [] ∧
      ipNativeRoutedDown c₀ (routedEv ev t address none) = [] ∧
      (ipNativeRoutedTime c₀ (routedEv ev t address none) = none ∨
        ipNativeRoutedTime c₀ (routedEv ev t address none) = some t.val) ∧
      (routedEv ev t address none).PreservesSix := by
  obtain ⟨below, above, -, down, time⟩ := routedEv_shows (c₀ := c₀) ev t address none
  rcases gives with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨below, above, down, .inl time, routedEv_preservesSix id _ _ _⟩
  · exact ⟨below, above, down, .inr time, routedEv_preservesSix id _ _ _⟩

/-- A datagram it gives up is for a transport, and the host accepts it. -/
theorem GivesUp6.accepted (gives : GivesUp6 t k full group ev) (bare : address = { v6 := address.v6 })
    (step : IpNativeRoutedStep c₀ st (routedEv ev t address none) st')
    (shown : ipNativeRoutedUp c₀ (routedEv ev t address none) = [up]) {pr : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (reads : ReadUp6 (.Upward (.Transport pr dg)) up) :
    ∃ protocol position, Accepted6 (hostConfigTaking (st.hostConfig c₀) { v6 := address.v6 }) full protocol position ∧
      protocol ≠ 58 := by
  rw [(routedEv_shows ..).2.2.1] at shown
  rw [routedEv_arrival bare] at step
  rcases gives with ⟨out, rfl⟩ | ⟨out, act, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, recv, _⟩ := arrivalEv6_own_step step id
    cases out with
    | transport protocol record =>
      obtain ⟨position, accepted, other, _⟩ := recv
      exact ⟨protocol, position, (accepted6_hostConfigWithStatic_iff _ _ _ _ _ _).mp accepted, other⟩
    | none => cases shown
    | error _ _ => cases shown; exact reads.elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, recv, _⟩ := arrivalEv6_own_step step id
    cases out with
    | transport _ _ => cases act <;> first | exact recv.elim | cases recv
    | none => cases shown
    | error _ _ => cases shown; exact reads.elim

/-- A refusal of the packet that IP gave up, as its state after that takes it. -/
theorem IpNativeUnifiedAt.refused_held
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom IpEvQuiet l₀ l)
    (now : U64) (taken : TakenAt6 st (hostOf c e4 e6 st.groups4 st.groups6) e6 s.host.now address.v6)
    (clock : callTime now ≤ s.host.now.val) (reads : ReadUp6 above up) (short : WellFormed6 full → limit6 full ≤ U32.max)
    (datagram : ∀ pr dg, above = .Upward (.Transport pr dg) → wire dg.packet.val = full ∧ ∃ protocol position,
      Accepted6 (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) { v6 := address.v6 }) full protocol position ∧
        protocol ≠ 58)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
    (back : RfcFormIpReading.ipBackUp why above) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ s'' es', (ipTakes R MB).refused s now why = ok s'' ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es' := by
  intro r
  have refusing {pr : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (which : Refused)
      (is_ : above = .Upward (.Transport pr dg)) (names : refusal_of why = ok (some (dg, which)))
      (shows : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
        [.handBack (wire dg.packet.val) (castOf dg.link)
          (match which with | .Protocol => .noTransport | .Port => .noPort)]) :
      ∃ s'' es', (ipTakes R MB).refused s now why = ok s'' ∧
        IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
        r.At (r.clock l now) es' := by
    obtain ⟨rfl, protocol, position, accepted, other⟩ := datagram pr dg is_
    have size : (wire dg.packet.val).length = dg.packet.length := by simp [wire, Slice.length]
    obtain ⟨s'', es', run, -, -, rel, timed, -⟩ := atSt.refused_v6_datagram_quiet now dg which why quiet taken
      (fun _ => clock) (by have := accepted.1.1; omega) accepted.1.2.1 ⟨protocol, position, accepted, other⟩
      (short accepted.1) names (by cases which <;> exact shows)
    exact ⟨s'', es', run, rel, timed⟩
  rcases back with rfl | ⟨pr, dg, is_, rfl⟩
  · cases above with
    | ProbeDue _ _ => cases up <;> exact reads.elim
    | Upward record =>
      cases record with
      | Error pr err =>
        obtain ⟨s'', es', run, rel, timed, -⟩ := atSt.refused_icmp_error_quiet now pr err quiet
        exact ⟨s'', es', run, rel, timed⟩
      | Transport pr dg =>
        exact refusing .Protocol rfl rfl (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
  · exact refusing .Port is_ rfl (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])

/-- **IP holds the packet put together**, and the layer above does with it what the form allows. -/
theorem IpNativeUnifiedAt.held_v6_fragment
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom IpEvQuiet l₀ l)
    (now : U64) (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' })
    (shows : UnifiedFragmentSuffix c₀ h xs es)
    (held : Holds6 (ipMem R MB) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ (callNow now) address s'
      { st with q := q' })
    (bare : address = { v6 := address.v6 })
    (taken : TakenAt6 st (hostOf c e4 e6 st.groups4 st.groups6) e6 (callNow now) address.v6)
    (table : q'.six = st.q.six) (six : s'.host.six = s.host.six)
    (limits : tableLimits s'.host = tableLimits s.host) (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host) (routes : q'.paths.routes = st.q.paths.routes)
    (admitted : s.host.now.val ≤ callTime now) (clock : s'.host.now = callNow now)
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) es) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    OnTime r l es (callTime now) (callTime now) ∧
      HeldThen (ipTakes R MB) r RfcFormIpReading.ipBackUp (IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀) s'
        (l ++ es) (h ++ xs) now := by
  intro r
  obtain ⟨k, full, group, ev, above, up, free, here, made, gives, step, shown, heldIs, reads, packet, left, host,
    release⟩ := held.gives
  obtain ⟨entry, n, z, body, code, member, -, -, -, finished, -⟩ := id made
  obtain ⟨below, untold, down, time, keeps⟩ := GivesUp6.shows (c₀ := c₀) (address := address) gives
  let done := routedEv ev (callNow now) address none
  have nowT : free.host.now.val = callTime now := by rw [host, clock, callNow_val]; rfl
  have before := runs_append_list atSt.runsInit (steps_of_judged run)
  have inv := atSt.native left table (by rw [host]; exact limits)
  -- Steps after the ones of the arrival, on the record
  have goes {fs : List IpNativeRoutedEv} {ys : List IpEv}
      (judged : Machines.Rfc.Runs (· = st) (JudgedStep c₀) (es ++ fs) { st with q := released q' k })
      (obs : UnifiedFragmentSuffix c₀ (h ++ xs) ys fs) (at_ : r.At (callTime now) fs) :=
    atSt.close_v6_fragment quiet judged (shows.append obs) left table (by rw [host]; exact six)
      (by rw [host]; exact limits) (by rw [host]; exact limit4) (by rw [host]; exact redirect) routes admitted
      (at_append timed at_) (.inr nowT)
  have clocked : r.clock (l ++ es) now = callTime now := by
    refine Nat.max_eq_left ?_
    rw [IpLayerTop.latest_append, ← atSt.now_eq]
    exact Nat.max_le.mpr ⟨admitted, latest_le_of_at r _ _ timed⟩
  have onTime {fs : List IpNativeRoutedEv} {sF : StackDriven.IpState R MB} {hF : List IpEv}
      (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ sF (l ++ es ++ fs) hF)
      (at_ : r.At (callTime now) fs) : OnTime r (l ++ es) fs (callTime now) (callTime now) := by
    obtain ⟨⟨_, _, _, _, _, _, final⟩, _⟩ := rel
    refine ipNativeRouted_onTime_of_runs before (fun k' r' inside open_ => ?_) final.runsInit
      final.inv.toRoutedInv.heldNone
      (fun f owed => by rw [← final.mtu_eq_base]; exact final.inv.toRoutedInv.owedWire f owed) at_
    by_cases same : k' = k
    · subst same
      cases pairwise_unique_val (ipNativeRoutedRuns_specInv before).1 inside member
      exact absurd ⟨n, z, finished⟩ open_
    · exact inv.sound k' r' (List.mem_filter.mpr ⟨inside, decide_eq_true same⟩)
  have doneAt : r.At (callTime now) [done] := fun e inside stamp when => by
    rw [List.mem_singleton.mp inside] at when
    rcases time with none_ | some_
    · cases none_.symm.trans when
    · exact (Option.some.inj (some_.symm.trans when)).symm.trans (callNow_val now)
  have doneRun := run.snoc (JudgedStep.of_reasoned step untold)
  have doneShows : UnifiedFragmentSuffix c₀ (h ++ xs) [.up (.record above)] [done] := by
    refine ⟨fun e inside => List.mem_singleton.mp inside ▸ keeps, ?_, ?_, ?_, ?_,
      errorTimes4_silent (.snoc (log := []) (.nil rfl) step.1) (List.Subset.refl _)
        (by rw [List.flatMap_singleton]; exact untold), by simp⟩ <;>
      rw [List.flatMap_singleton]
    · exact below
    · exact untold
    · rw [shown]; exact .cons (readUp6_to_reading above up reads) .nil
    · rw [down]; exact .nil
  obtain ⟨extra, q, atFree, freeSix, tail, freeAt, _⟩ := goes doneRun doneShows doneAt
  have freeAt' : r.At (callTime now) ([done] ++ extra) := fun e inside => freeAt e (by
    rw [List.append_assoc]; exact List.mem_append_right _ inside)
  have freeRel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ free (l ++ es ++ ([done] ++ extra))
      (h ++ xs ++ [.up (.record above)]) := by
    have rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ free _ _ := ⟨⟨_, _, _, _, _, _, atFree⟩, tail⟩
    simpa only [List.append_assoc] using rel
  have now_ : callTime now ≤ free.host.now.val := nowT.ge
  refine ⟨?_, ?_, some above, heldIs, fun x same => ?_⟩
  · have whole := ipNativeRouted_onTime_of_runs atSt.runsInit
      (fun k entry member _ => atSt.inv.toRoutedInv.sound k entry member)
      (runs_append_list atSt.runsInit (steps_of_judged doneRun)) inv.heldNone
      (fun f owed => by rw [← atSt.mtu_eq_base]; exact inv.owedWire f owed) (at_append timed doneAt)
    intro recoverable
    obtain ⟨ext, own, from_, ends⟩ := whole recoverable
    refine ⟨done :: ext, fun e inside => ?_, fun e inside stamp when => ?_, by
      simpa only [List.append_assoc, List.singleton_append] using ends⟩
    · rcases List.mem_cons.mp inside with rfl | rest
      · exact ⟨below, untold⟩
      · exact own e rest
    · rcases List.mem_cons.mp inside with rfl | rest
      · exact (doneAt _ List.mem_cons_self stamp when).ge
      · exact from_ e rest stamp when
  · let gone : IpNativeRoutedEv := .evolved (.normal (.releaseHeld (callTime now) k))
    have let_go : IpNativeRoutedStep c₀ { st with q := q' } gone { st with q := released q' k } := by
      refine ⟨.normal id _ id ⟨here, entry, n, z, q'.paths, q'.pmtu4, member, finished, ?_, ?_, ?_⟩,
        IpEvolvedEv.noEnd4 rfl⟩
      · simp [ipChoices, RfcFormIpReading.ipHostChoices]
      · simp [ipChoices, RfcFormIpReading.ipHostChoices]
      · simp [released, show q'.held = some k from here]
    obtain ⟨extra, q, atGone, _, tail, goneAt, _⟩ := goes
      (run.snoc (judgedStep_plain let_go (by rintro _ ⟨⟩; rfl)))
      (ys := [.released]) ⟨fun e inside => List.mem_singleton.mp inside ▸ id, rfl, rfl, .nil, .nil, rfl, by simp⟩
      (fun e inside stamp when => by rw [List.mem_singleton.mp inside] at when; exact (Option.some.inj when).symm)
    have at_ : r.At (callTime now) ([gone] ++ extra) := fun e inside => goneAt e (by
      rw [List.append_assoc]; exact List.mem_append_right _ inside)
    have rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ free (l ++ es ++ ([gone] ++ extra))
        (h ++ xs ++ [.released]) := by
      have rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ free _ _ := ⟨⟨_, _, _, _, _, _, atGone⟩, tail⟩
      simpa only [List.append_assoc] using rel
    exact ⟨free, _, (release now).1, rel, by rw [clocked]; exact at_, by rw [clocked]; exact onTime rel at_⟩
  · cases same
    refine ⟨⟨free, _, (release now).1, freeRel, by rw [clocked]; exact freeAt', by
      rw [clocked]; exact onTime freeRel freeAt'⟩, fun why back => ?_⟩
    obtain ⟨kept, keeps, refuses⟩ := (release now).2 why back
    have there : (hostOf c e4 e6 st.groups4 st.groups6) = ({ st with q := q' } : IpEvolvedState).hostConfig c₀ :=
      left.host.symm
    obtain ⟨s'', es', refused, rel, at_⟩ := atFree.refused_held tail now (full := full) (address := address)
      (by rw [show free.host.now = callNow now from (congrArg (·.now) host).trans clock]
          exact taken.of_same rfl rfl (congrArg (·.held) freeSix))
      now_ reads made.short (fun pr dg is_ => ⟨(packet pr dg is_).1, by
        subst is_
        rw [there]
        exact GivesUp6.accepted gives bare step.1 shown reads⟩) why back
    have at' : r.At (callTime now) es' := by
      have same : r.clock (l ++ (es ++ [done] ++ extra)) now = callTime now := by
        refine Nat.max_eq_left ?_
        rw [← atFree.now_eq]; exact nowT.le
      rwa [same] at at_
    have rel' : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s'' (l ++ es ++ ([done] ++ extra ++ es'))
        (h ++ xs ++ [.up (.record above), .above (.refusal why)]) := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using rel
    exact ⟨kept, keeps, s'', _, (refuses).trans refused, rel', by rw [clocked]; exact at_append freeAt' at', by
      rw [clocked]; exact onTime rel' (at_append freeAt' at')⟩

#print axioms GivesUp6.accepted
#print axioms IpNativeUnifiedAt.refused_held
#print axioms IpNativeUnifiedAt.held_v6_fragment

end StackGlue.Poll
