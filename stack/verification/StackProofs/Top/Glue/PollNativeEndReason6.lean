import StackProofs.Top.Glue.PollEntryIpNativePrepareExpire6
import StackProofs.Top.Glue.PollNativeIpRingUnique
import StackProofs.Top.Glue.PollNativeOwedHop6Route
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeEndOwed6
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv

/-! # Why the timer ends an IPv6 reassembly with a message, or with none

The host owes a Time Exceeded to a first hop of its path, or has one of the reasons of `QuietEnd6`
for none. A host with no IPv6 address, which every MTU below 1,280 octets has, holds no address to
send from. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What the event of an IPv6 reassembly that ends at `now` leaves to say: the reason for no message,
or a first hop of the message `owe`. -/
def EndReason6 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (q : Whole.State)
    (now : Nat) (k : Key) (owe : Option StackBoundary.Frame) : Prop :=
  (owe = none → ∃ r, (k, r) ∈ q.reasm ∧ QuietEnd6 cfg r4 r6 q now r) ∧
  ∀ f, owe = some f → byteAt f.bytes 0 / 16 = 6 ∧
    OrderedFirstHopWithStatic cfg r4 r6 q.paths now (Whole.key6 f.bytes) f.nextHop

/-- A host with no IPv6 address owes no message when a reassembly ends. -/
theorem no_end_message_without_address {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {q q' : Whole.State} {now : Nat} {k : Key} {f : StackBoundary.Frame}
    (entries : ReasmV6Inv (hostOf c e4 [] g4 g6) q.reasm) :
    ¬ Whole.Step (hostOf c e4 [] g4 g6) ipChoices q (.expireReasm6 now k (some f)) q' := by
  intro step
  obtain ⟨r, facts⟩ := step_expire_reasm6_facts step
  obtain ⟨z, _, out, x, first, _, report, rfl, _, _⟩ := facts.reply
  have response := report.2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, source⟩ := response
  refine noOwn6 c e4 g4 g6 ⟨_, (source.2.2.2 ?_).1⟩
  rintro ⟨own | loop, -, -, -⟩
  · exact noOwn6 c e4 g4 g6 ⟨_, own⟩
  · refine ((entries k r facts.mem facts.key_v6).1 z first).invDestination.1 ?_
    have small : v6Dst z.invoking < 2 ^ 128 := (IpLayerWire.beNat_lt _ 24 16).trans_eq (by norm_num)
    rw [BitVec.toNat_ofNat] at loop
    exact (Nat.mod_eq_of_lt small).symm.trans loop

/-- The end of an IPv6 reassembly in the native record has its reason, or its route. -/
theorem NativeEndSlot6Post.explained
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    {atIdx : Usize} {eff : U64} (admitted : s.host.now.val ≤ eff.val) (bounded : eff.val < U64.max)
    (inside : atIdx.val < s.reasm.count.val) {ss : Slice reasm.Slot} {bs : Slice U8}
    (slots : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (octets : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    {hvl : atIdx.val < ss.val.length} (active : (ss.val[atIdx.val]'hvl).phase.isActive = true)
    (six : (ss.val[atIdx.val]'hvl).key.version = .V6) {r : FictionetSpec.Ip.Host.Reassembly}
    (member : (keyOf (ss.val[atIdx.val]'hvl).key, r) ∈ st.q.reasm)
    (unfinished : ¬ ∃ n z, Finished r n z) (due : r.deadline ≤ eff.val) {table : HostConfig}
    (reasm : ReasmInv (ipMem R MB) table s.reasm st.q.reasm)
    (slot : SlotMatches table s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) (keyOf (ss.val[atIdx.val]'hvl).key) r)
    {h1 r1} {owe : Option StackBoundary.Frame}
    (post : NativeEndSlot6Post c₀ c e4 e6 r4 r6 g4 g6 s st atIdx eff ss hvl h1 r1 owe) :
    ∃ sg6, EndOwed6 c e4 e6 r4 r6 g4 g6 (redirOf s.host) st.q eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe
      sg6 := by
  by_cases empty : e6 = []
  · subst empty
    cases owe with
    | none => exact ⟨none, .of_no_address member⟩
    | some f =>
      obtain ⟨⟨_, _, taken, _⟩, _⟩ := post.step
      have step : Whole.Step (st.hostConfig c₀) _ _ _ _ := (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).1 taken
      rw [host] at step
      exact absurd step (no_end_message_without_address entries)
  · obtain ⟨h1', r1', owe', sg6, full⟩ := end_slot6_evolved s st.q (inv.toEvolved (.inr empty))
      (reasmV6Inv_stored entries) atIdx eff admitted bounded inside ss bs slots octets hvl active six r member
      reasm slot unfinished due
    have same := Library.ok_inj (post.run.symm.trans full.end_slot_ok)
    obtain rfl : h1 = h1' := congrArg (·.host) same
    obtain rfl : owe = owe' := by
      have := List.append_cancel_left (Owes.unique post.inv.owed full.inv.owed)
      cases owe <;> cases owe' <;> simp_all
    exact ⟨sg6, full.silent, full.routed⟩

/-- The cached IPv4 routes give no reason for silence over IPv6. -/
theorem QuietEnd6.of_routes6 {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {q : Whole.State} {now : Nat} {r : FictionetSpec.Ip.Host.Reassembly}
    (quiet : QuietEnd6 cfg r4 r6
      { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } } now r) :
    QuietEnd6 cfg r4 r6 q now r := by
  rcases quiet with first | overlap | ⟨z, first, forbidden | limit | ring | noHop | noAddress⟩
  · exact .inl first
  · exact .inr (.inl overlap)
  · exact .inr (.inr ⟨z, first, .inl forbidden⟩)
  · exact .inr (.inr ⟨z, first, .inr (.inl limit)⟩)
  · exact .inr (.inr ⟨z, first, .inr (.inr (.inl ring))⟩)
  · exact .inr (.inr ⟨z, first, .inr (.inr (.inr (.inl
      (noFirstHop6_of_route rfl (filter_v6_route_eq rfl).symm noHop))))⟩)
  · exact .inr (.inr ⟨z, first, .inr (.inr (.inr (.inr noAddress)))⟩)

/-- What the end leaves in the record without the IPv4 routes gives its reason, or its route, in the
whole record. -/
theorem EndOwed6.reason {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {redirect : Option (U32 × U32 × U8 × U32)}
    {q : Whole.State} {now : Nat} {k : Key} {owe : Option StackBoundary.Frame} {sg6 : Option U128}
    (owed : EndOwed6 c e4 e6 r4 r6 g4 g6 none
      { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } } now k owe sg6)
    (kept : ConfiguredPaths c redirect q.paths) (clean : IpNativeStaticRoutes6Clean r6 q.paths) :
    EndReason6 (hostOf c e4 e6 g4 g6) r4 r6 q now k owe := by
  refine ⟨fun none => ?_, fun f some => ?_⟩
  · obtain ⟨r, member, quiet⟩ := owed.1 none
    exact ⟨r, member, quiet.of_routes6⟩
  · have frame := owed.2 f some
    have hop := frame.firstHop kept clean (r4 := r4) none
    rw [hostConfigTaking_none] at hop
    exact ⟨frame.version, hop⟩

/-- The events of the timer at `st`: the clock, an owed message that no longer fits its path, the end
of an IPv4 reassembly, and the end of an IPv6 one, with its reason or its route. -/
inductive TimerEvent (c₀ : Config) (st : IpEvolvedState) : IpNativeRoutedEv → Prop where
  | clock (now : Nat) (keep4 : Nat → Bool) (keep6 : PathEntry → Bool) :
      TimerEvent c₀ st (.evolved (.normal (.age now keep4 keep6)))
  | tooBig (now : Nat) (f : StackBoundary.Frame) : TimerEvent c₀ st (.evolved (.normal (.outTooBig now f)))
  | end4 {e : IpNativeRoutedEv} {now : Nat} {k : Key} (ends : e.reasmEnd = some (now, k))
      (four : ∀ source destination id, k ≠ .v6 source destination id) : TimerEvent c₀ st e
  | end6 {now : Nat} {k : Key} {owe : Option StackBoundary.Frame}
      (reason : EndReason6 (st.hostConfig c₀) st.routes4 st.routes6 st.q now k owe) :
      TimerEvent c₀ st (.evolved (.normal (.expireReasm6 now k owe)))
  | end6Over {now : Nat} {k : Key} {owe : Option StackBoundary.Frame} (clock : U64) (gateway : U128)
      (reason : EndReason6 (st.hostConfig c₀) st.routes4 st.routes6 st.q now k owe) :
      TimerEvent c₀ st (.evolved (.routed (.expireReasm6 now k owe) clock.val none (some gateway)))

/-- A run of the timer. -/
abbrev TimerRun (c₀ : Config) (st : IpEvolvedState) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (· = st) (fun a e b => IpNativeRoutedStep c₀ a e b ∧ TimerEvent c₀ a e) es st'

/-- Runs of steps put end to end. -/
theorem runs_trans {step : IpEvolvedState → IpNativeRoutedEv → IpEvolvedState → Prop}
    {init : IpEvolvedState → Prop} {a b : IpEvolvedState} {l1 l2 : List IpNativeRoutedEv}
    (first : Machines.Rfc.Runs init step l1 a) (second : Machines.Rfc.Runs (· = a) step l2 b) :
    Machines.Rfc.Runs init step (l1 ++ l2) b := by
  induction second with
  | nil here => subst here; simpa using first
  | snoc _ more grown => rw [← List.append_assoc]; exact grown.snoc more

/-- A run of one event of the timer. -/
theorem TimerRun.of_one {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) [e] st') (event : TimerEvent c₀ st e) :
    TimerRun c₀ st [e] st' := by
  generalize one : [e] = log at run
  cases run with
  | nil _ => cases one
  | @snoc before mid _ last earlier step =>
    obtain ⟨none, same⟩ := List.append_inj' (s₁ := []) one rfl
    subst none
    cases same
    generalize empty : ([] : List IpNativeRoutedEv) = log at earlier
    cases earlier with
    | nil here => subst here; exact (Machines.Rfc.Runs.nil (init := (· = _)) rfl).snoc (log := []) ⟨step, event⟩
    | snoc _ _ => simp at empty

/-- A run whose events are the timer's at every state is a run of the timer. -/
theorem TimerRun.of_events {c₀ : Config} {st st' : IpEvolvedState} {es : List IpNativeRoutedEv}
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (each : ∀ e ∈ es, ∀ a, TimerEvent c₀ a e) : TimerRun c₀ st es st' := by
  induction run with
  | nil here => exact .nil here
  | snoc _ step grown =>
    exact (grown fun e member => each e (List.mem_append_left _ member)).snoc
      ⟨step, each _ (List.mem_append_right _ (List.mem_singleton_self _)) _⟩

#print axioms NativeEndSlot6Post.explained
#print axioms EndOwed6.reason
#print axioms QuietEnd6.of_routes6

end StackGlue.Poll
