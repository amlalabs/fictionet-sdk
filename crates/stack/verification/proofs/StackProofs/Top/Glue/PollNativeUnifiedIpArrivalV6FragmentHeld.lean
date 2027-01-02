import StackProofs.Top.Glue.PollNativeGivesUp6
import StackProofs.Top.Glue.PollNativeRefused6
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6FragmentClose

/-! # IP holds an IPv6 packet put together from fragments

The layer above takes it, refuses it, or lets it go (`HeldThen`). IP gives it up as the event that ends its
reassembly says (`Holds6`), and a refusal then is one of a packet that came whole. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerHost IpLayerTop IpLayerId4 IpLayerReassemble IpLayerV4 IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s s' : StackDriven.IpState im} {l₀ l es : List IpNativeRoutedEv} {h xs : List IpEv} {st st' : IpEvolvedState}
  {q' : Whole.State} {ev : Whole.Ev} {address : TakenAddress} {k : Key} {full : List UInt8} {group : Bool} {t : U64}
  {up : Whole.Up} {above : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))}

/-- **The layer above refuses what IP handed up**, with the steps on the record. -/
theorem IpNativeUnifiedAt.refused6
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom (IpEvQuiet apart) l₀ l)
        (came : Came c₀ l)
    (now : U64) (admitted : s.host.now.val ≤ callTime now)
    (handed : Handed6 c₀ (hostOf c e4 e6 st.groups4 st.groups6) st (callNow now) above) {why}
    (back : RfcFormIpReading.ipBackUp why above) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s'' es', (ipTakes im).refused s now why = ok s'' ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      r.At (r.clock l now) es' ∧ OnTime r l es' (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨s'', es', st', run, took⟩ := atSt.routedAt.refused6 admitted h handed back
  obtain ⟨q', rfl⟩ : ∃ q', st' = { st with q := q' } := ⟨_, took.same.1⟩
  obtain ⟨-, limit4, redirect⟩ := took.host
  have shows : UnifiedSuffix apart c₀ h [.above (.refusal why)] es' :=
    { took.tells with
      quiet := fun e inside => (took.events e inside).quiet c₀, quiet4 := took.quiet4, crosses := by simp }
  rw [show r.clock l now = callTime now from Nat.max_eq_left (atSt.now_eq ▸ admitted)]
  obtain ⟨extra, _, here, -, tail, at_, onTime, -⟩ := atSt.close_v6 quiet took.run took.ids
    (fun e inside => ⟨_, took.events e inside⟩) (.inr came.grow) shows took.left took.same.2.2
    (refused_held run) limit4 redirect took.same.2.1 admitted (at_callTime took.timed)
    (atSt.in_time (took.clock.imp_left fun ⟨same, still, untimed⟩ => ⟨same, congrArg (·.q.aged) still, untimed⟩))
  exact ⟨s'', es' ++ extra, run, ⟨⟨_, _, _, _, _, _, here⟩, tail⟩, ipOwnClock_at at_, onTime⟩

/-- **IP holds the packet put together**, and the layer above does with it what the form allows. -/
theorem IpNativeUnifiedAt.held_v6_fragment
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom (IpEvQuiet apart) l₀ l)
    (now : U64) (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' })
    (ids : RoutedIdsRun c₀ st (hostIds s.host) es { st with q := q' } (hostIds s'.host))
    (events : ∀ e ∈ es, ∃ now, Arrived6 now e) (shows : UnifiedSuffix apart c₀ h xs es) (came : Came c₀ (l ++ es))
    (held : Holds6 (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ (callNow now) address s'
      { st with q := q' })
    (table : q'.six = st.q.six)
    (same : SameHeld s s') (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host) (routes : q'.paths.routes = st.q.paths.routes)
    (admitted : s.host.now.val ≤ callTime now) (clock : s'.host.now = callNow now)
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) es) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    OnTime r l es (callTime now) (callTime now) ∧
      HeldThen (ipTakes im) r RfcFormIpReading.ipBackUp (IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀) s'
        (l ++ es) (h ++ xs) now := by
  intro r
  obtain ⟨k, full, group, ev, above, up, free, here, made, taken, finishes, gives, step, shown, heldIs, reads,
    packet, left, host, release⟩ := held.gives
  obtain ⟨entry, n, z, body, code, member, -, -, -, finished, -⟩ := id made
  replace gives : GivesUp6 (callNow now) k full group ev := gives
  obtain ⟨below, untold, down, time, event⟩ := gives.shows (c₀ := c₀) (address := address)
  let done := routedEv ev (callNow now) address none
  have nowT : free.host.now.val = callTime now := by rw [host, clock, callNow_val]; rfl
  have before := runs_append_list atSt.runsInit (steps_of_judged run)
  have inv := atSt.native left table (same.trans (.of_host host)).settled
  -- Steps after the ones of the arrival, on the record
  have goes {fs : List IpNativeRoutedEv} {ys : List IpEv}
      (judged : Machines.Rfc.Runs (· = st) (JudgedStep c₀) (es ++ fs) { st with q := released q' k })
      (more : RoutedIdsRun c₀ st (hostIds s.host) (es ++ fs) { st with q := released q' k } (hostIds s'.host))
      (new : ∀ e ∈ fs, ∃ now, Arrived6 now e) (obs : UnifiedSuffix apart c₀ (h ++ xs) ys fs)
      (at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) fs) :=
    atSt.close_v6 quiet judged (by rw [host]; exact more) (List.forall_mem_append.mpr ⟨events, new⟩)
      (.inr (by rw [← List.append_assoc]; exact came.grow)) (shows.append obs) left table
      (same.trans (.of_host host)) (by rw [host]; exact limit4) (by rw [host]; exact redirect) routes admitted
      (at_append timed at_) (.inr nowT)
  have clocked : r.clock (l ++ es) now = callTime now := by
    refine Nat.max_eq_left ?_
    rw [IpLayerTop.latest_append, ← atSt.now_eq]
    exact Nat.max_le.mpr ⟨admitted, latest_le_of_at r _ _ (ipOwnClock_at timed)⟩
  have onTime {fs : List IpNativeRoutedEv} {sF : StackDriven.IpState im} {hF : List IpEv}
      (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ sF (l ++ es ++ fs) hF)
      (at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) fs) : OnTime r (l ++ es) fs (callTime now) (callTime now) := by
    obtain ⟨⟨_, _, _, _, _, _, final⟩, _⟩ := rel
    refine ipNativeRouted_onTime_of_runs atSt.floor before (fun k' r' inside open_ => ?_) final.runs
      final.inv.heldNone
      (final.inv.owedFits final.mtu_eq_base) final.reportsGo at_
    by_cases same : k' = k
    · exact absurd (finishes _ inside same) open_
    · exact inv.sound k' r' (List.mem_filter.mpr ⟨inside, decide_eq_true same⟩)
  have doneAt : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) [done] := fun e inside stamp when => by
    rw [List.mem_singleton.mp inside] at when
    rcases time with none_ | some_
    · cases none_.symm.trans when
    · exact (Option.some.inj (some_.symm.trans when)).symm.trans (callNow_val now)
  have doneRun := run.snoc (event.judged step untold)
  have doneIds := ids.snoc step.1 (routedEv_ids step.1 (gives.imp (fun ⟨_, is_⟩ => is_ ▸ rfl) fun ⟨_, _, is_⟩ => is_ ▸ trivial))
  have doneShows : UnifiedSuffix apart c₀ (h ++ xs) [.up (.record above)] [done] := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, List.forall_mem_singleton.mpr (event.quiet c₀),
      errorTimes4_silent (.snoc (log := []) (.nil rfl) step.1) (List.Subset.refl _)
        (by rw [List.flatMap_singleton]; exact untold),
      by simpa using (gives.handed taken step.1 shown reads packet left.host).named⟩ <;>
      rw [List.flatMap_singleton]
    · exact below
    · exact untold
    · rw [shown]; exact .cons (readUp6_to_reading above up reads) .nil
    · rw [down]; exact .nil
  obtain ⟨extra, q, atFree, freeSix, tail, freeAt, _⟩ := goes doneRun doneIds (List.forall_mem_singleton.mpr ⟨_, event⟩)
    doneShows doneAt
  have freeAt' : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) ([done] ++ extra) := fun e inside => freeAt e (by
    rw [List.append_assoc]; exact List.mem_append_right _ inside)
  have freeRel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ free (l ++ es ++ ([done] ++ extra))
      (h ++ xs ++ [.up (.record above)]) := by
    have rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ free _ _ := ⟨⟨_, _, _, _, _, _, atFree⟩, tail⟩
    simpa only [List.append_assoc] using rel
  refine ⟨?_, ?_, some above, heldIs, fun x same => ?_⟩
  · have whole := ipNativeRouted_onTime_of_runs atSt.floor atSt.runsInit
      (fun k entry member _ => atSt.inv.sound k entry member)
      (atSt.runs.append doneIds) inv.heldNone
      (inv.owedFits atSt.mtu_eq_base) ⟨_, inv.six.held, fun call inside => atSt.dueFits call inside _⟩
      (at_append timed doneAt)
    intro recoverable
    obtain ⟨ext, own, from_, ends⟩ := whole recoverable
    refine ⟨done :: ext, fun e inside => ?_, fun e inside stamp when => ?_, by
      simpa only [List.append_assoc, List.singleton_append] using ends⟩
    · rcases List.mem_cons.mp inside with rfl | rest
      · exact ⟨below, untold⟩
      · exact own e rest
    · rcases List.mem_cons.mp inside with rfl | rest
      · exact (doneAt _ List.mem_cons_self stamp (ipMovesTo_some when)).ge
      · exact from_ e rest stamp when
  · let gone : IpNativeRoutedEv := .evolved (.normal (.releaseHeld (callTime now) k))
    have let_go : IpNativeRoutedStep c₀ { st with q := q' } gone { st with q := released q' k } := by
      refine ⟨.normal id _ id ⟨here, entry, n, z, q'.paths, q'.pmtu4, member, finished, ?_, ?_, ?_⟩,
        IpEvolvedEv.noEnd4 rfl⟩
      · simp [ipChoices, RfcFormIpReading.ipHostChoices]
      · simp [ipChoices, RfcFormIpReading.ipHostChoices]
      · simp [released, show q'.held = some k from here]
    have letting : Arrived6 now gone := .inr ⟨.releaseHeld (callTime now) k, {}, none, ⟨id, id⟩, rfl⟩
    obtain ⟨extra, q, atGone, _, tail, goneAt, _⟩ := goes
      (run.snoc (judgedStep_plain let_go (by rintro _ ⟨⟩; rfl))) (ids.snoc let_go (.still rfl))
      (List.forall_mem_singleton.mpr ⟨now, letting⟩) (ys := [.released])
      ⟨⟨rfl, rfl, .nil, .nil⟩, List.forall_mem_singleton.mpr (letting.quiet c₀), rfl, by simp⟩
      (fun e inside stamp when => by rw [List.mem_singleton.mp inside] at when; exact (Option.some.inj when).symm)
    have at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) ([gone] ++ extra) := fun e inside => goneAt e (by
      rw [List.append_assoc]; exact List.mem_append_right _ inside)
    have rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ free (l ++ es ++ ([gone] ++ extra))
        (h ++ xs ++ [.released]) := by
      have rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ free _ _ := ⟨⟨_, _, _, _, _, _, atGone⟩, tail⟩
      simpa only [List.append_assoc] using rel
    exact ⟨free, _, (release now).1, rel, by rw [clocked]; exact ipOwnClock_at at_, by rw [clocked]; exact onTime rel at_⟩
  · cases same
    refine ⟨⟨free, _, (release now).1, freeRel, by rw [clocked]; exact ipOwnClock_at freeAt', by
      rw [clocked]; exact onTime freeRel freeAt'⟩, fun why back => ?_⟩
    obtain ⟨kept, keeps, refuses⟩ := (release now).2 why back
    have handed := (gives.handed taken step.1 shown reads packet left.host).of_same (st' := { st with q := q })
      fun _ => takenFor6_same (atFree.hostConfig_eq.trans left.host.symm) rfl rfl (freeSix.trans table.symm) rfl _
    obtain ⟨s'', es', refused, ⟨rel, fresh⟩, at_, -⟩ := atFree.refused6 .refl
      (by simpa only [List.append_assoc] using came.grow (es := [done] ++ extra)) now nowT.le handed back
    have at' : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) es' :=
      ipOwnClock_at_outside (fun e inside => (fresh.extract e inside).2.1) <| by
      have same : r.clock (l ++ (es ++ [done] ++ extra)) now = callTime now := by
        refine Nat.max_eq_left ?_
        rw [← atFree.now_eq]; exact nowT.le
      rwa [same] at at_
    have rel' : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s'' (l ++ es ++ ([done] ++ extra ++ es'))
        (h ++ xs ++ [.up (.record above), .above (.refusal why)]) := by
      have rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s'' _ _ := ⟨rel, tail.append fresh.extract⟩
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using rel
    exact ⟨kept, keeps, s'', _, (refuses).trans refused, rel', by rw [clocked]; exact ipOwnClock_at (at_append freeAt' at'), by
      rw [clocked]; exact onTime rel' (at_append freeAt' at')⟩

end StackGlue.Poll
