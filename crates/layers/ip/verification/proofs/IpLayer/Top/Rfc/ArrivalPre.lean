import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.RunsLatestKept
import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Top.Rfc.IpRelCore

/-! # Arrivals that end expired reassemblies first

This file: `ArriveGoal`, `arrive_goal_of_pre`, `PreFacts`, `pre_facts`, `steps_before_arrival`, `pre_of_arrival`,
`reasmV6Inv_of_pre4`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## Arrivals that end expired reassemblies first

`Ip::expire_key` ends the overdue reassembly of the arriving fragment's key, or every overdue one when the key
has none, before the fragment is taken: the arrival's events are silent `expireReasm`s (`pre`) and then its own. Everything an arrival proves is proved
from the state the `pre` events leave, and `arrive_goal_of_pre` takes it back to the state before them. -/

/-- What an arrival must provide (`fictionet_core`'s `MeetsRfc.arrive`) after the log `l`, with the events
`es`: the state it leaves is related unless it holds a fragment, its events are at the call's time and on time,
a held fragment is settled by `HeldThen` and leaves a log `Rests` holds of, and the upper layer's refusal
of a record handed up is taken. -/
structure ArriveGoal
    {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}
    (m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K) (r : Machines.Rfc E B U W D)
    (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (s' : S) (a : fictionet_core.layer.Arrival Ab Rf) (b : Bl) (now : U64) (l : List E)
    (h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)) (Rests : List E → Prop) (es : List E) : Prop where
  rel : a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: Machines.Calls.answer a)
  at_clock : r.At (r.clock l now) es
  on_time : Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now)
  held_then : a = .Held → Machines.Calls.HeldThen m r backUp Rel s' (l ++ es) (h ++ [.below b]) now
  refused : ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
    Rel s'' (l ++ es ++ es') (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
    r.At (r.clock (l ++ es) now) es' ∧
    Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)
  rests : a = .Held → Rests (l ++ es)

/-- What an arrival must provide, from the state after its `pre` events, is enough for the state before them. -/
theorem arrive_goal_of_pre
    {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}
    (m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K) (r : Machines.Rfc E B U W D)
    (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (s' : S) (a : fictionet_core.layer.Arrival Ab Rf) (b : Bl) (now : U64) (l pre : List E)
    (h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)) (Rests : List E → Prop)
    (hclk : r.clock (l ++ pre) now = r.clock l now)
    (hat : r.At (r.clock l now) pre)
    (hont : Machines.Calls.OnTime r l pre (r.clock l now) (r.clock l now))
    (hG : ∃ es, ArriveGoal m r backUp Rel s' a b now (l ++ pre) h Rests es) :
    ∃ es, ArriveGoal m r backUp Rel s' a b now l h Rests es := by
  obtain ⟨es, hg⟩ := hG
  have hat1 := hg.at_clock
  have hont1 := hg.on_time
  have href := hg.refused
  refine ⟨pre ++ es,
    { rel := fun hne => by simpa [List.append_assoc] using hg.rel hne, at_clock := ?_, on_time := ?_,
      held_then := fun hh => by simpa [List.append_assoc] using hg.held_then hh, refused := ?_,
      rests := fun hh => by simpa [List.append_assoc] using hg.rests hh }⟩
  · intro e he t' ht'
    rcases List.mem_append.mp he with h1 | h2
    · exact hat e h1 t' ht'
    · rw [← hclk]; exact hat1 e h2 t' ht'
  · intro hrec
    have h1 := hont hrec
    have h2 := hont1 (by rw [hclk]; exact h1)
    rw [hclk] at h2
    simpa [List.append_assoc] using h2
  · intro x hx why hbu
    obtain ⟨s'', es', hok, hrel2, hat2, hont2⟩ := href x hx why hbu
    refine ⟨s'', es', hok, by simpa [List.append_assoc] using hrel2, ?_, ?_⟩
    · simpa [List.append_assoc] using hat2
    · simpa [List.append_assoc] using hont2

/-- After the `pre` events: the calls are still what the log takes and gives, the host clock is the log's
latest time, the call's time is unchanged, and the `pre` events are at that time and on time. -/
structure PreFacts (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l pre : List Whole.Ev) (h : List IpEv) (now : U64) : Prop where
  kept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading (l ++ pre) h
  now_eq : s1.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest (l ++ pre)
  clock_eq : (Whole.wholeAnyIds4 H ipChoices).clock (l ++ pre) now =
    (Whole.wholeAnyIds4 H ipChoices).clock l now
  at_clock : (Whole.wholeAnyIds4 H ipChoices).At
    ((Whole.wholeAnyIds4 H ipChoices).clock l now) pre
  on_time : Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l pre
    ((Whole.wholeAnyIds4 H ipChoices).clock l now)
    ((Whole.wholeAnyIds4 H ipChoices).clock l now)

/-- The `pre` events of an arrival leave a related state with the same clock, and are on time. -/
theorem pre_facts
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l pre : List Whole.Ev} {h : List IpEv}
    (now : U64) (t : Nat)
    (hrun : IpLayerRuns.Runs H ipChoices l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hkept : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow : s.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest l)
    (ht : t = max (min now.val (U64.max - 1)) s.host.now.val)
    (hrun_pre : IpLayerRuns.Runs H ipChoices (l ++ pre) q0) (hH0 : HostIs mem H q0 (hostOf c e4 e6 g4 g6))
    (hinv1 : IpInv mem c e4 e6 g4 g6 s1 q0)
    (hio : ∀ e ∈ pre,
      (Whole.wholeAnyIds4 H ipChoices).below e = [] ∧
      (Whole.wholeAnyIds4 H ipChoices).above e = [] ∧
      (Whole.wholeAnyIds4 H ipChoices).up e = [] ∧
      (Whole.wholeAnyIds4 H ipChoices).down e = [] ∧
      (Whole.wholeAnyIds4 H ipChoices).time e = some t)
    (hnow1 : (pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) :
    PreFacts H c e4 e6 g4 g6 s1 l pre h now := by
  have hclk : (Whole.wholeAnyIds4 H ipChoices).clock l now = t := by
    unfold Machines.Rfc.clock Machines.callTime; rw [← hnow]; omega
  have hn1 : s1.host.now.val = (Whole.wholeAnyIds4 H ipChoices).latest (l ++ pre) := by
    rcases hnow1 with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · subst hp; rw [hn, hnow]; simp
    · rw [latest_append, latest_all_some (Whole.wholeAnyIds4 H ipChoices) pre t (fun e he => (hio e he).2.2.2.2) hp, ← hnow, hn]; omega
  have hat : (Whole.wholeAnyIds4 H ipChoices).At ((Whole.wholeAnyIds4 H ipChoices).clock l now) pre := by
    intro e he t' ht'
    rw [(hio e he).2.2.2.2, Option.some.injEq] at ht'; rw [← ht', hclk]
  refine { kept := ?_, now_eq := hn1, clock_eq := ?_, at_clock := hat, on_time := ?_ }
  · have := kept_step (xs := []) hrun_pre hkept
      (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff.mpr (fun e he => (hio e he).1)])
      (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff.mpr (fun e he => (hio e he).2.1)])
      (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff.mpr (fun e he => (hio e he).2.2.1)])
      (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff.mpr (fun e he => (hio e he).2.2.2.1)])
    simpa using this
  · unfold Machines.Rfc.clock Machines.callTime; rw [← hn1, ← hnow]
    rcases hnow1 with ⟨_, hn⟩ | ⟨_, hn⟩ <;> (first | (rw [hn]; omega) | rw [hn])
  · exact onTime_of_runs mem H c e4 e6 g4 g6 s s1 l pre q q0 hrun hinv hH0.now hrun_pre hinv1 _ hat

/-- The events before an arrival are steps of the host with nothing in or out, at the arrival's time, and take the
counters of IPv4 Identifications to the host's. -/
theorem steps_before_arrival
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {pre : List Whole.Ev}
    (hpre : IpLayerExpire.ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre) (late : s.host.now.val ≤ t) :
    IdsRun mem (hostOf c e4 e6 g4 g6) c q (hostIds s.host) pre q0 (hostIds s1.host) ∧
    (∀ e ∈ pre,
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t) ∧
    ((pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) := by
  rcases hpre with hpre | ⟨ds, ag, hdrops⟩
  · refine ⟨hpre.ids, fun e he => ⟨(hpre.io e he).below, (hpre.io e he).above, (hpre.io e he).up,
      (hpre.io e he).down, (hpre.io e he).time⟩, ?_⟩
    by_cases hp : pre = []
    · exact Or.inl ⟨hp, by rw [hpre.none_expired hp]⟩
    · exact Or.inr ⟨hp, hpre.now_eq hp⟩
  · refine ⟨hdrops.ids late, fun e he => ?_, ?_⟩
    · rw [hdrops.pre_eq] at he
      rcases List.mem_append.mp he with h | h
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h
        have io := IpLayerFrontFitting.outTooBig_io (hostOf c e4 e6 g4 g6) ipChoices t f
        exact ⟨io.below, io.above, io.up, io.down, io.time⟩
      · exact hdrops.ag_io e h
    · by_cases hp : pre = []
      · exact Or.inl ⟨hp, by rw [hdrops.none_dropped hp]⟩
      · exact Or.inr ⟨hp, hdrops.now_eq hp⟩

/-- The `pre` events of an arrival: the silent expiries of `Ip::expire_key` at `t`, or the owed queue's
settling. -/
theorem pre_of_arrival
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat} {ct : Whole.State → Prop}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l pre : List Whole.Ev}
    (hpre : IpLayerExpire.ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre) (late : s.host.now.val ≤ t)
    {H : Whole.Hosts} (hH : HostIs mem H q (hostOf c e4 e6 g4 g6))
    (hrun : DrawsRun H ct (counterOf c) (hostIds s.host) l q) :
    DrawsRun H ct (counterOf c) (hostIds s1.host) (l ++ pre) q0 ∧
    HostIs mem H q0 (hostOf c e4 e6 g4 g6) ∧
    (∀ e ∈ pre,
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t) ∧
    ((pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) ∧
    (q0.aged = q.aged ∨ q0.aged = t) := by
  obtain ⟨steps, io, clock⟩ := steps_before_arrival hpre late
  obtain ⟨hrun', hH'⟩ := runs_append_steps hrun hH steps
    (fun e he => Whole.not_reconfig_of_below_nil (io e he).1 (io e he).2.1)
    (fun e he => Whole.not_setsHost_of_above_nil (io e he).2.1)
  exact ⟨hrun', hH', io, clock, IpLayerRuns.runs_aged_at steps.runs (fun e he => Or.inr (io e he).2.2.2.2)⟩

/-- The reassembly table of the state an IPv4 arrival's `pre` events leave has no IPv6 slot the arrival's
state had not. -/
theorem reasmV6Inv_of_pre4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {pre : List Whole.Ev}
    (hpre : IpLayerExpire.ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm) :
    ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm := by
  rcases hpre with hpre | hpre
  · exact fun k r hm => hinv6 k r (hpre.reasm_sub _ hm)
  · obtain ⟨ds, ag, hdrops⟩ := hpre
    have hq0 := hdrops.state_eq
    have : q0.reasm = q.reasm := by rw [hq0]
    rw [this]; exact hinv6

end IpLayerTop
