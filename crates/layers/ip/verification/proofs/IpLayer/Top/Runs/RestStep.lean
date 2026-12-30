import IpLayer.Top.Runs.CleanParts
import IpLayer.Top.Runs.OneWay
import IpLayer.Top.Runs.OwedHops4
import IpLayer.Top.Runs.OwnHops
import IpLayer.Top.Runs.OwnMessage
import IpLayer.Top.Runs.RestFollows

/-! # Every event keeps the rest of a datagram behind its last fragment that left

`RestFollows.step`: after any event of IP's record the later fragments at the front are of the datagram whose fragment left last on
the link, and have its next hop. A change of the addresses or routes checks the octets of each message owed too, so then those with
more fragments behind them must be sound (`CleanParts`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost IpLayerOwedSource IpLayerV4

set_option autoImplicit false

namespace IpLayerTop

/-- The owed messages that a native event sends on the link. -/
def owedOnLink : IpNativeRoutedEv → List StackBoundary.Frame
  | .inHost .. => []
  | e => owedSent e

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {ev : Whole.Ev} {q q' : Whole.State} {wide cfg : HostConfig}
  {last : Option StackBoundary.Frame} {owed owed' : List StackBoundary.Frame} {f g : StackBoundary.Frame}

/-! ## The checks of the messages owed -/

private theorem thins_moved {P : StackBoundary.Frame → StackBoundary.Frame → Prop}
    (each : List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ P f f') owed owed') : Thins (fun _ o => o ≠ none) owed owed' := by
  induction each with
  | nil => exact .nil
  | cons one _ ih => exact .keep nofun one.1 ih

/-- The messages that wait for their first fragment to leave may get new next hops. -/
private theorem RestFollows.moved {P : StackBoundary.Frame → StackBoundary.Frame → Prop} (rest : RestFollows last owed)
    (moved : ∃ others, owed' = owed.takeWhile laterFragment ++ others ∧
      List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ P f f') (owed.dropWhile laterFragment) others) : RestFollows last owed' := by
  obtain ⟨others, rfl, each⟩ := moved
  exact rest.thin (R := fun begun f o => if begun then o = some f else o ≠ none) ⟨_, _, Thins.same _, thins_moved each, rfl⟩
    (fun is => by cases is; rfl) (fun _ _ gone => by cases gone) rest.chain.behind (fun _ _ => id) (fun _ gone => absurd rfl gone)

/-- A check that says the same of two parts of one datagram, when they have one next hop. -/
private theorem RestFollows.checked {check : Bool → StackBoundary.Frame → Option StackBoundary.Frame} (rest : RestFollows last owed)
    (same : ∀ begun f f', check begun f = some f' → f'.bytes = f.bytes)
    (stays : ∀ f f', check true f = some f' → f'.nextHop = f.nextHop)
    (together : ∀ begun, ∀ g ∈ owed, ∀ f ∈ owed, NextPart g f → (begun = true → f.nextHop = g.nextHop) → check begun g = none →
      check begun f = none) : RestFollows last (recheckAll check owed) := by
  have goes {begun : Bool} {f g f' : StackBoundary.Frame} (next : NextPart g f) (hop : begun = true → f.nextHop = g.nextHop)
      (gone : g ∈ owed ∧ check begun g = none) (kept : f ∈ owed ∧ check begun f = some f') : False := by
    have := together begun g gone.1 f kept.1 next hop gone.2
    rw [kept.2] at this; cases this
  exact rest.thin (R := fun begun f o => f ∈ owed ∧ check begun f = o)
    ⟨_, _, (Thins.of_filterMap (same true) _).imp fun f inside _ is => ⟨(List.takeWhile_sublist _).subset inside, is⟩,
      (Thins.of_filterMap (same false) _).imp fun f inside _ is => ⟨(List.dropWhile_sublist _).subset inside, is⟩, rfl⟩
    (fun kept => stays _ _ kept.2) (fun next hop => goes next fun _ => hop) rest.chain.behind (fun _ _ => id) fun next =>
        goes next nofun

/-- The fragments of one datagram go one way. -/
private theorem Follows.one_way (way : SameWay (last.toList ++ owed)) (follows : Follows NextPart last owed) :
    Follows (fun g f => NextPart g f ∧ f.nextHop = g.nextHop) last owed := by
  induction owed generalizing last with
  | nil => trivial
  | cons f rest ih =>
    refine ⟨fun later => ?_, ih (List.isChain_append.mp way).2.1 follows.2⟩
    obtain ⟨g, rfl, next⟩ := follows.1 later
    exact ⟨g, rfl, next, ((List.isChain_cons_cons.mp way).1 later).2⟩

/-- The messages for a next hop that the link gave up go. -/
private theorem RestFollows.unreachable (rest : RestFollows last owed) (way : SameWay owed) (nh : List UInt8) :
    RestFollows last (owed.filter fun f => decide (f.nextHop ≠ nh)) := by
  have goes {f g f' : StackBoundary.Frame} (hop : f.nextHop = g.nextHop) (gone : Option.guard (fun f => decide (f.nextHop ≠ nh)) g =
      none) :
      ¬ Option.guard (fun f => decide (f.nextHop ≠ nh)) f = some f' := by
    simp_all [Option.guard]
  have same f f' (kept : Option.guard (fun f : StackBoundary.Frame => decide (f.nextHop ≠ nh)) f = some f') : f' = f :=
    (Option.guard_eq_some_iff.mp kept).1.symm
  refine rest.thin (R := fun _ f o => Option.guard (fun f => decide (f.nextHop ≠ nh)) f = o)
    ⟨_, _, .of_filterMap (fun f f' kept => congrArg _ (same f f' kept)) _, .of_filterMap
        (fun f f' kept => congrArg _ (same f f' kept)) _, ?_⟩
    (fun kept => congrArg _ (same _ _ kept)) (fun _ hop => goes hop)
    (rest.chain.behind.one_way ?_) (fun _ _ => And.left) (fun next => goes next.2)
  · rw [← List.filterMap_append, List.takeWhile_append_dropWhile, List.filterMap_eq_filter]
  · rw [← List.takeWhile_append_dropWhile (p := laterFragment) (l := owed)] at way
    exact (List.isChain_append.mp way).2.1

/-- New addresses or a new router leave the message `f` owed: an IPv4 one, or an IPv6 one that still has a source and a next hop. -/
private def Stays6 (cfg : HostConfig) (paths : HostPaths) (begun : Bool) (f : StackBoundary.Frame) : Prop :=
  f.nextHop.length = 4 ∨ (40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6) ∧ SourceHeld6 cfg f.bytes ∧
    ∃ hop, OwedHop cfg (FirstHop cfg paths (Whole.key6 f.bytes)) begun f hop

private theorem thins_revalidated6 {paths : HostPaths} {begun : Bool} (kept : Revalidated6 cfg paths begun owed owed') :
    Thins (fun f o => (o = none → ¬ Stays6 cfg paths begun f) ∧
      ∀ f', o = some f' → Stays6 cfg paths begun f ∧ (begun = true → f'.nextHop = f.nextHop)) owed owed' := by
  induction kept with
  | nil => exact .nil
  | keep4 four _ ih => exact .keep ⟨nofun, fun _ is => by cases is; exact ⟨.inl four, fun _ => rfl⟩⟩ rfl ih
  | keep6 _ packet held first _ ih =>
    exact .keep ⟨nofun, fun _ is => by
      cases is
      exact ⟨.inr ⟨packet, held, _, first⟩, fun is => by rw [OwedHop, ite_eq_left is] at first; exact first.1⟩⟩ rfl ih
  | drop6 v6 gone _ ih =>
    exact .drop ⟨fun _ stays => stays.elim v6 fun ⟨packet, held, hop⟩ =>
      gone.elim (· packet) (·.elim (· held) (· hop)), nofun⟩ ih

private theorem OwnHops.four (hops : OwnHops st) (inside : f ∈ st.q.owed) (four : (frameKey f).ipv6 = false) : Owed4 f :=
  (hops.owed f inside).resolve_right fun ⟨packet, _⟩ => by rw [frameKey6 packet.1 packet.2] at four; cases four

private theorem OwnHops.six (hops : OwnHops st) (inside : f ∈ st.q.owed) (six : (frameKey f).ipv6 = true) :
    (40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6) ∧ f.nextHop.length ≠ 4 := by
  obtain four | ⟨packet, -⟩ := hops.owed f inside
  · rw [frameKey4 four.version] at six; cases six
  · exact ⟨packet, fun four => by have := (hops.owed4 inside four).version; omega⟩

/-- Two parts of one datagram stay or go together. -/
private theorem Stays6.next {paths : HostPaths} {begun : Bool} (hops : OwnHops st) (before : g ∈ st.q.owed) (inside : f ∈ st.q.owed)
    (next : NextPart g f) (hop : begun = true → f.nextHop = g.nextHop) (stays : Stays6 cfg paths begun f) :
    Stays6 cfg paths begun g := by
  cases six : (frameKey g).ipv6 with
  | false => exact .inl (hops.four before six).hop
  | true =>
    have packet := (hops.six before six).1
    have two := hops.six inside (next.path ▸ six)
    obtain ⟨-, held, there, first⟩ := stays.resolve_left two.2
    have path := next.path
    have same := path
    rw [frameKey6 two.1.1 two.1.2, frameKey6 packet.1 packet.2] at same
    refine .inr ⟨packet, ?_, there, ?_⟩
    · have words := same
      rw [Whole.key6, Whole.key6, PathKey.mk.injEq] at words
      unfold SourceHeld6 at held ⊢
      rwa [← words.2.1, ← words.2.2.1]
    · rw [← same]
      unfold OwedHop at first ⊢
      split at first
      · rename_i begun; rwa [ite_eq_left begun, ← hop begun, ← path]
      · rename_i whole; rwa [ite_eq_right whole]

/-- New IPv6 addresses take all parts of a datagram away, or none. -/
private theorem RestFollows.revalidated6 {paths : HostPaths} (rest : RestFollows last st.q.owed) (hops : OwnHops st)
    (kept : EachOwed (Revalidated6 cfg paths) st.q.owed owed') : RestFollows last owed' := by
  obtain ⟨-, ahead, others, front, back, rfl⟩ := kept
  exact rest.thin (R := fun begun f o => f ∈ st.q.owed ∧ (o = none → ¬ Stays6 cfg paths begun f) ∧
      ∀ f', o = some f' → Stays6 cfg paths begun f ∧ (begun = true → f'.nextHop = f.nextHop))
    ⟨_, _, (thins_revalidated6 front).imp fun f inside _ is => ⟨(List.takeWhile_sublist _).subset inside, is⟩,
      (thins_revalidated6 back).imp fun f inside _ is => ⟨(List.dropWhile_sublist _).subset inside, is⟩, rfl⟩
    (fun kept => (kept.2.2 _ rfl).2 rfl)
    (fun next hop gone kept => gone.2.1 rfl ((kept.2.2 _ rfl).1.next hops gone.1 kept.1 next fun _ => hop))
    rest.chain.behind (fun _ _ => id)
    fun next gone kept => gone.2.1 rfl ((kept.2.2 _ rfl).1.next hops gone.1 kept.1 next nofun)

private theorem word4_inj {a b : U32} (same : natBytes 4 a.val = natBytes 4 b.val) : a = b :=
  UScalar.eq_of_val_eq (IpLayerWire.natBytes4_inj _ _ (IpLayerWire.u32_lt _) (IpLayerWire.u32_lt _) same)

/-- The check of a change of the settings says the same of two parts of one IPv4 datagram. -/
private theorem recheck4_together {view : IpAdmissionView} {clock : U64} {begun : Bool} (before : Owed4 g) (four : Owed4 f)
    (clean : WellFormed4 g.bytes ∧ Clean4 g.bytes) (path : frameKey f = frameKey g)
    (datagram : Host.key4 f.bytes = Host.key4 g.bytes) (hop : begun = true → f.nextHop = g.nextHop)
    (gone : view.recheckBoth clock begun g = none) : view.recheckBoth clock begun f = none := by
  rw [frameKey4 four.version, frameKey4 before.version] at path
  have words := path
  rw [key4_words four.long, key4_words before.long, PathKey.mk.injEq] at words
  have source := word4_inj words.2.1
  have destination := word4_inj words.2.2.1
  have tos : wireTos4 f.bytes = wireTos4 g.bytes := UScalar.eq_of_val_eq words.2.2.2
  have protocol : v4Protocol f.bytes = v4Protocol g.bytes := (Key.v4.inj datagram).2.2.1
  have admits : view.admits4 f.bytes ↔ view.admits4 g.bytes := by simp only [IpAdmissionView.admits4, source, protocol]
  have goes : view.hop4 clock f.bytes = view.hop4 clock g.bytes := by simp only [IpAdmissionView.hop4, source, destination, tos]
  rw [IpAdmissionView.recheckBoth, ite_eq_left before.hop, IpAdmissionView.recheck4] at gone
  rw [IpAdmissionView.recheckBoth, ite_eq_left four.hop, IpAdmissionView.recheck4]
  cases begun with
  | true => simp_all
  | false => simp_all

private theorem word6_inj {a b : U128} (same : natBytes 16 a.val = natBytes 16 b.val) : a = b :=
  UScalar.eq_of_val_eq (IpLayerWire.natBytes16_inj _ _ (IpLayerWire.u128_lt _) (IpLayerWire.u128_lt _) same)

/-- So it does of two parts of one IPv6 datagram. -/
private theorem recheck6_together {view : IpAdmissionView} {clock : U64} {begun : Bool}
    (before : 40 ≤ g.bytes.length ∧ byteAt g.bytes 0 / 16 = 6) (packet : 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6)
    (path : frameKey f = frameKey g) (gone : view.recheck6 clock begun g = none) : view.recheck6 clock begun f = none := by
  rw [frameKey6 packet.1 packet.2, frameKey6 before.1 before.2, Whole.key6, Whole.key6, PathKey.mk.injEq,
    IpLayerV6.source6_eq _ packet.1, IpLayerV6.source6_eq _ before.1, IpLayerV6.destination6_eq _ packet.1,
    IpLayerV6.destination6_eq _ before.1, ← wireSource6_val, ← wireSource6_val, ← wireDestination6_val,
    ← wireDestination6_val] at path
  have source := word6_inj path.2.1
  have destination := word6_inj path.2.2.1
  unfold IpAdmissionView.recheck6 IpAdmissionView.admits6 IpAdmissionView.hop6 v6Version at gone ⊢
  simp only [source, destination]
  cases begun <;> simp_all

/-! ## The events -/

/-- What an event makes the host owe is a datagram with its first fragment first. -/
private theorem takenStep_follows (step : TakenStep wide cfg ipChoices { q with sent4 := [] } ev q') :
    Follows NextPart none (owedMadeBy ev) := by
  by_cases settings : ev.Reconfig
  · cases ev <;> trivial
  rw [show owedMadeBy ev = ev.owes by cases ev <;> rfl]
  exact (takenStep_reply step settings).elim Reply4.follows Reply6.follows

private theorem RestFollows.taken (rest : RestFollows last ({ q with sent4 := [] } : Whole.State).owed)
    (step : TakenStep wide cfg ipChoices { q with sent4 := [] } ev q') :
    RestFollows ((owedSentBy ev).getLast?.or last) q'.owed := by
  have new := takenStep_follows step
  cases ev with
  | icmp4 => obtain ⟨-, -, -, _, _, -, moved, rfl⟩ := step; exact (rest.moved moved).append new
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, -, moved, rfl⟩ := step
    exact (rest.moved moved).append new
  | out =>
    obtain ⟨_, _, facts⟩ := step_out_facts (takenStep_plain rfl step)
    have way := facts.same_way
    rw [takenStep_out_owed step] at rest way
    exact rest.sent way
  | outUnsent => obtain ⟨_, queue, _, rfl⟩ := step; rw [queue] at rest; exact rest.gone
  | outTooBig => obtain ⟨_, queue, _, _, rfl⟩ := step; rw [queue] at rest; exact rest.gone
  | linkUnreachable => obtain ⟨way, _, -, rfl⟩ := step; exact rest.unreachable way _
  | _ =>
    refine (?_ : q'.owed = _) ▸ rest.append new
    simp only [TakenStep, Whole.Step, Whole.Aged, Whole.Queued6] at step
    grind [owedMadeBy, Whole.State.owe]

private theorem RestFollows.host (rest : RestFollows last st.q.owed) (hops : OwnHops st) (quiet : ¬ ev.SetsHost)
    (step : HostStep (st.hosts c₀) ipChoices { st.q with sent4 := [] } ev q') :
    RestFollows ((owedSentBy ev).getLast?.or last) q'.owed := by
  by_cases settings : ev.Reconfig
  · cases ev with
    | linkMtu =>
      rcases step with ⟨_, rfl⟩ | ⟨_, _, kept, rfl⟩
      · exact rest
      · exact rest.revalidated6 hops kept
    | linkAddress =>
      rcases step with ⟨_, rfl⟩ | ⟨_, _, kept, rfl⟩
      · exact rest
      · exact rest.revalidated6 hops kept
    | setGateway4 => exact absurd trivial quiet
    | _ => exact settings.elim
  · have rest : RestFollows last ({ st.q with sent4 := [] } : Whole.State).owed := rest
    exact rest.taken (takenStep_self.2 ((hostStep_iff settings).1 step))

private theorem Follows.ended (follows : Follows NextPart last owed)
    (whole : ∀ g ∈ last, hasMore g = false) : Follows NextPart none owed := by
  cases owed with
  | nil => trivial
  | cons f rest =>
    refine ⟨fun later => ?_, follows.2⟩
    obtain ⟨g, is, next⟩ := follows.1 later
    exact absurd next.more (by simp [whole g is])

/-- **Every event keeps the later fragments behind the fragment before them.** -/
theorem RestFollows.step (rest : RestFollows last st.q.owed) (hops : OwnHops st)
    (clean : ∀ t, e.settingClock = some t → CleanParts st.q.owed) (step : IpNativeRoutedStep c₀ st e st') :
    RestFollows ((owedOnLink e).getLast?.or last) st'.q.owed := by
  have both {view : IpAdmissionView} {clock : U64} (clean : CleanParts st.q.owed) :
      RestFollows last (recheckAll (view.recheckBoth clock) st.q.owed) :=
    rest.checked (fun _ _ _ kept => congrArg Prod.fst (recheckBoth_owedWire kept))
      (fun f f' kept => by
        unfold IpAdmissionView.recheckBoth IpAdmissionView.recheck4 IpAdmissionView.recheck6 at kept
        grind)
      fun begun g before f inside next hop gone => by
        cases is : (frameKey f).ipv6 with
        | false =>
          have four := hops.four before (next.path ▸ is)
          obtain ⟨datagram, more⟩ := next.four is
          exact recheck4_together four (hops.four inside is) (clean g before four.version more) next.path datagram hop gone
        | true =>
          have one := hops.six before (next.path ▸ is)
          have two := hops.six inside is
          rw [IpAdmissionView.recheckBoth, ite_eq_right one.2] at gone
          rw [IpAdmissionView.recheckBoth, ite_eq_right two.2]
          exact recheck6_together one.1 two.1 next.path gone
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, made, rfl⟩ := step
    refine rest.append ?_
    rcases made with ⟨rfl, -⟩ | ⟨_, -, -, -, -, -, -, _, _, _, error, cut, carries, -⟩
    · trivial
    · exact (reply_error4 cut carries error).follows
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, moved, -, rfl⟩ := step; exact rest.moved moved
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, moved, -, rfl⟩ := step
      exact rest.moved moved
  | inHost _ ev _ =>
    obtain ⟨start, q, move, rfl⟩ := step.inside
    by_cases out : ∃ t f, ev = .out t f
    · obtain ⟨t, f, rfl⟩ := out
      obtain ⟨older, _, frames, newer, queue, datagram, -, is, behind⟩ := move.first
      have goes := takenStep_out_owed move.step
      obtain ⟨-, none_⟩ := List.cons.inj ((congrArg State.owed is).symm.trans goes)
      obtain ⟨g, last_, whole⟩ := datagram.last_part
      rw [queue] at rest
      have after : Follows NextPart none newer := rest.chain.right.ended (by
        rw [List.getLast?_append, last_]; rintro _ ⟨⟩; exact whole)
      dsimp only
      rw [← none_, behind]
      exact rest.left.left.append after
    · have other := fun t f is => out ⟨t, f, is⟩
      obtain ⟨same, none_⟩ := move.stays other
      have one := move.step
      rw [same] at one
      have rest : RestFollows last ({ st.q with sent4 := [] } : Whole.State).owed := rest
      have kept := rest.taken one
      rw [show owedSentBy ev = [] by cases ev <;> first | rfl | exact absurd rfl (other _ _)] at kept
      dsimp only
      rw [none_, List.append_nil]
      exact kept
  | evolved ev =>
    have ends := step.2.1
    replace step := step.1
    have emptied : RestFollows last ({ st.q with sent4 := [] } : Whole.State).owed := rest
    cases ev with
    | normal =>
      obtain ⟨⟨quiet, _, ⟨_, host, rfl⟩, rfl⟩, -⟩ := step
      have kept := rest.host hops quiet host
      exact kept
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      have kept := emptied.taken (takenStep_self.2 whole)
      exact kept
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, rfl⟩, rfl⟩ := step
      have kept := emptied.taken taken
      exact kept
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨_, whole, rfl⟩, rfl⟩, rfl⟩ := step
      obtain ⟨-, _, -, -, -, -, rfl⟩ := whole
      exact rest
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      obtain ⟨-, -, -, -, -, _, _, -, rfl⟩ := whole
      exact rest
    | commit => obtain ⟨_, rfl⟩ := step; exact both (clean _ rfl)
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨_, rfl⟩ := step; exact both (clean _ rfl)
      | group change =>
        obtain ⟨_, _, _, rfl⟩ := step
        rw [change.state_owed st]
        refine rest.append ?_
        unfold IpGroupCall.bornIn
        split
        · exact ⟨fun later => absurd later (by rw [change.call.frameFrom_whole]; exact Bool.false_ne_true), trivial⟩
        · trivial
      | timeout _ ok => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step; cases ok <;> exact rest
    | configuredOut =>
      obtain ⟨_, queue, _, _, way, _, rfl⟩ := step
      rw [queue] at rest way
      exact rest.sent way
    | configuredOutUnsent => obtain ⟨_, queue, _, _, rfl⟩ := step; rw [queue] at rest; exact rest.gone
    | configuredExpire4 => cases ends
    | configuredReconfig6 =>
      obtain ⟨-, -, -, _, cases_⟩ := step
      have kept {view : IpAdmissionView} {clock : U64} : RestFollows last (recheckAll (view.recheck .V6 clock) st.q.owed) :=
        rest.checked (fun _ _ _ kept => congrArg Prod.fst (recheck_six_owedWire kept))
          (fun f f' kept => by unfold IpAdmissionView.recheck IpAdmissionView.recheck6 at kept; grind)
          fun begun g before f inside next _ gone => by
            cases is : (frameKey f).ipv6 with
            | false => simp [IpAdmissionView.recheck, (hops.four before (next.path ▸ is)).hop] at gone
            | true =>
              have one := hops.six before (next.path ▸ is)
              have two := hops.six inside is
              simp only [IpAdmissionView.recheck, one.2, two.2, ↓reduceIte] at gone ⊢
              exact recheck6_together one.1 two.1 next.path gone
      rcases cases_ with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> exact kept

end IpLayerTop
