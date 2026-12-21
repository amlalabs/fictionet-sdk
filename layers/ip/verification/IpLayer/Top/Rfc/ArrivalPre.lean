import IpLayer.Top.Rfc.RunsLatestKept
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Top.Rfc.IpRelCore

/-! # Arrivals that end the reassembly of their key first

This file: `ArriveGoal`, `arrive_goal_of_pre`, `PreFacts`, `pre_facts`, `pre_of_arrival4`,
`reasmV6Inv_of_pre4`, `pre_of_arrival6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## Arrivals that end the reassembly of their key first

`Ip::expire_key` ends an overdue reassembly of the arriving fragment's key before the fragment is taken: the
arrival's events are one silent `expireReasm` (`pre`) and then its own. Everything an arrival proves is proved
from the state the `pre` events leave, and `arrive_goal_of_pre` takes it back to the state before them. -/

/-- What an arrival must provide (`fictionet_core`'s `MeetsRfc.arrive`) after the log `l`, with the events
`es`: the state it leaves is related unless it holds a fragment, its events are at the call's time and on time,
a held fragment is settled by `HeldThen`, and the upper layer's refusal of a record handed up is taken. -/
structure ArriveGoal
    {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}
    (m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K) (r : Machines.Rfc E B U W D)
    (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (s' : S) (a : fictionet_core.layer.Arrival Ab Rf) (b : Bl) (now : U64) (l : List E)
    (h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)) (es : List E) : Prop where
  rel : a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: Machines.Calls.answer a)
  at_clock : r.At (r.clock l now) es
  on_time : Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now)
  held_then : a = .Held → Machines.Calls.HeldThen m r backUp Rel s' (l ++ es) (h ++ [.below b]) now
  refused : ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
    Rel s'' (l ++ es ++ es') (h ++ .below b :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
    r.At (r.clock (l ++ es) now) es' ∧
    Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)

/-- What an arrival must provide, from the state after its `pre` events, is enough for the state before them. -/
theorem arrive_goal_of_pre
    {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}
    (m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K) (r : Machines.Rfc E B U W D)
    (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (s' : S) (a : fictionet_core.layer.Arrival Ab Rf) (b : Bl) (now : U64) (l pre : List E)
    (h : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N))
    (hclk : r.clock (l ++ pre) now = r.clock l now)
    (hat : r.At (r.clock l now) pre)
    (hont : Machines.Calls.OnTime r l pre (r.clock l now) (r.clock l now))
    (hG : ∃ es, ArriveGoal m r backUp Rel s' a b now (l ++ pre) h es) :
    ∃ es, ArriveGoal m r backUp Rel s' a b now l h es := by
  obtain ⟨es, hg⟩ := hG
  have hat1 := hg.at_clock
  have hont1 := hg.on_time
  have href := hg.refused
  refine ⟨pre ++ es,
    { rel := fun hne => by simpa [List.append_assoc] using hg.rel hne, at_clock := ?_, on_time := ?_,
      held_then := fun hh => by simpa [List.append_assoc] using hg.held_then hh, refused := ?_ }⟩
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
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (l pre : List Whole.Ev) (h : List IpEv) (now : U64) : Prop where
  kept : Machines.Calls.Kept (Whole.whole H ipChoices) RfcFormIpReading.ipReading (l ++ pre) h
  now_eq : s1.host.now.val = (Whole.whole H ipChoices).latest (l ++ pre)
  clock_eq : (Whole.whole H ipChoices).clock (l ++ pre) now =
    (Whole.whole H ipChoices).clock l now
  at_clock : (Whole.whole H ipChoices).At
    ((Whole.whole H ipChoices).clock l now) pre
  on_time : Machines.Calls.OnTime (Whole.whole H ipChoices) l pre
    ((Whole.whole H ipChoices).clock l now)
    ((Whole.whole H ipChoices).clock l now)

/-- The `pre` events of an arrival leave a related state with the same clock, and are on time. -/
theorem pre_facts
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l pre : List Whole.Ev} {h : List IpEv}
    (now : U64) (t : Nat)
    (hrun : IpLayerRuns.Runs H ipChoices l q)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hkept : Machines.Calls.Kept (Whole.whole H ipChoices) RfcFormIpReading.ipReading l h)
    (hnow : s.host.now.val = (Whole.whole H ipChoices).latest l)
    (ht : t = max (min now.val (U64.max - 1)) s.host.now.val)
    (hrun_pre : IpLayerRuns.Runs H ipChoices (l ++ pre) q0) (hH0 : H.now q0 = hostOf c e4 e6 g4 g6)
    (hinv1 : IpInv mem c e4 e6 g4 g6 s1 q0)
    (hio : ∀ e ∈ pre,
      (Whole.whole H ipChoices).below e = [] ∧
      (Whole.whole H ipChoices).above e = [] ∧
      (Whole.whole H ipChoices).up e = [] ∧
      (Whole.whole H ipChoices).down e = [] ∧
      (Whole.whole H ipChoices).time e = some t)
    (hnow1 : (pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) :
    PreFacts H c e4 e6 g4 g6 s1 l pre h now := by
  have hclk : (Whole.whole H ipChoices).clock l now = t := by
    unfold Machines.Rfc.clock Machines.callTime; rw [← hnow]; omega
  have hn1 : s1.host.now.val = (Whole.whole H ipChoices).latest (l ++ pre) := by
    rcases hnow1 with ⟨hp, hn⟩ | ⟨hp, hn⟩
    · subst hp; rw [hn, hnow]; simp
    · rw [latest_append, latest_all_some (Whole.whole H ipChoices) pre t (fun e he => (hio e he).2.2.2.2) hp, ← hnow, hn]; omega
  have hat : (Whole.whole H ipChoices).At ((Whole.whole H ipChoices).clock l now) pre := by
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
  · exact onTime_of_runs mem H c e4 e6 g4 g6 s s1 l pre q q0 hrun hinv hH0 hrun_pre hinv1 _ hat

/-- The events an arrival logs when it settles the owed queue first (`IpLayerFrontFitting.SettlePre`):
`outTooBig` at `t`, taking and giving nothing, leaving the clock at `t` when any is made. -/
private theorem pre_of_settle
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat} {init : Whole.State → Prop}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l pre : List Whole.Ev}
    (hpre : IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre)
    {H : Whole.Hosts} (hH : H.now q = hostOf c e4 e6 g4 g6)
    (hrun : Machines.Rfc.Runs init (Whole.HostStep H ipChoices) l q) :
    Machines.Rfc.Runs init (Whole.HostStep H ipChoices) (l ++ pre) q0 ∧
    H.now q0 = hostOf c e4 e6 g4 g6 ∧
    (∀ e ∈ pre,
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t) ∧
    ((pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) ∧
    q0.reasm = q.reasm ∧ (q0.aged = q.aged ∨ q0.aged = t) := by
  obtain ⟨ds, ag, hdrops⟩ := hpre
  have hruns := hdrops.runs; have hq0 := hdrops.state_eq; have hnil := hdrops.none_dropped
  have hcons := hdrops.now_eq; have hpre_eq := hdrops.pre_eq; have hag := hdrops.ag_io
  have hio : ∀ e ∈ pre,
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t := by
    intro e he
    rw [hpre_eq] at he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h
      exact ⟨(IpLayerFrontFitting.outTooBig_io _ _ _ f).below, (IpLayerFrontFitting.outTooBig_io _ _ _ f).above,
        (IpLayerFrontFitting.outTooBig_io _ _ _ f).up, (IpLayerFrontFitting.outTooBig_io _ _ _ f).down, (IpLayerFrontFitting.outTooBig_io _ _ _ f).time⟩
    · exact hag e h
  obtain ⟨hrun', hH'⟩ := runs_append_steps hrun hH hruns
    (fun e he hr => by
      rw [hpre_eq] at he
      rcases List.mem_append.mp he with h | h
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h; exact hr
      · exact Whole.not_reconfig_of_below_nil (hag e h).1 hr)
    (fun e he hs => by
      rw [hpre_eq] at he
      rcases List.mem_append.mp he with h | h
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h; exact hs
      · exact Whole.not_setsHost_of_above_nil (hag e h).2.1 hs)
  refine ⟨hrun', hH', hio, ?_, by rw [hq0],
    IpLayerRuns.runs_aged_at hruns (fun e he => Or.inr (hio e he).2.2.2.2)⟩
  by_cases hp : pre = []
  · exact Or.inl ⟨hp, by rw [hnil hp]⟩
  · exact Or.inr ⟨hp, hcons hp⟩

/-- The `pre` events of an IPv4 arrival: nothing, one silent `expireReasm4` at `t`, or the owed queue's
settling. -/
theorem pre_of_arrival4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat} {init : Whole.State → Prop}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l pre : List Whole.Ev}
    (hpre : ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre)
    {H : Whole.Hosts} (hH : H.now q = hostOf c e4 e6 g4 g6)
    (hrun : Machines.Rfc.Runs init (Whole.HostStep H ipChoices) l q) :
    Machines.Rfc.Runs init (Whole.HostStep H ipChoices) (l ++ pre) q0 ∧
    H.now q0 = hostOf c e4 e6 g4 g6 ∧
    (∀ e ∈ pre,
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t) ∧
    ((pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) ∧
    (q0.aged = q.aged ∨ q0.aged = t) := by
  rcases hpre with hpre | hpre
  · rcases hpre with ⟨rfl, rfl, rfl⟩ | ⟨ev0, hexp⟩
    · exact ⟨by simpa using hrun, hH, (fun e he => by cases he), Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
    · have hpe := hexp.pre_eq; subst hpe
      have hst := hexp.step; have hb := hexp.below_nil; have ha := hexp.above_nil
      have hu := hexp.up_nil; have hd := hexp.down_nil; have htm := hexp.time_eq
      have hnow1 := hexp.now_eq
      have hr : ¬ ev0.Reconfig := fun hr => by
        rw [Whole.time_reconfig (H := .fixed (hostOf c e4 e6 g4 g6)) hr] at htm; cases htm
      exact ⟨Machines.Rfc.Runs.snoc hrun ((Whole.hostStep_iff hr).2 (by rw [hH]; exact hst)),
        by rw [Whole.step_now hst (Whole.not_setsHost_of_above_nil ha)]; exact hH, fun e he => by
        simp only [List.mem_singleton] at he; subst he; exact ⟨hb, ha, hu, hd, htm⟩, Or.inr ⟨by simp, hnow1⟩,
        IpLayerRuns.step_aged_at hst (Or.inr htm)⟩
  · obtain ⟨h1, h1', h2, h3, _, h5⟩ := pre_of_settle hpre hH hrun
    exact ⟨h1, h1', h2, h3, h5⟩

/-- The reassembly table of the state an IPv4 arrival's `pre` events leave has no IPv6 slot the arrival's
state had not. -/
theorem reasmV6Inv_of_pre4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {pre : List Whole.Ev}
    (hpre : ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm) :
    ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm := by
  rcases hpre with hpre | hpre
  · rcases hpre with ⟨_, _, rfl⟩ | ⟨ev0, hexp⟩
    · exact hinv6
    · have hn6 : ∀ t p0 g0 pos0 fld0, ev0 ≠ .frag6 t p0 g0 pos0 fld0 := by
        intro t p0 g0 pos0 fld0 heq; have hb0 := hexp.below_nil; rw [heq] at hb0; cases hb0
      have hn6e : ∀ t p0 g0 pos0 fld0 old, ev0 ≠ .evictReasm6 t p0 g0 pos0 fld0 old := by
        intro t p0 g0 pos0 fld0 old heq; have hb0 := hexp.below_nil; rw [heq] at hb0; cases hb0
      exact (reasmV6Inv_of_step hexp.step hn6 hinv6).resolve_right (fun ⟨t, p, g, pos, fld, old, _, h, _⟩ => hn6e t p g pos fld old h)
  · obtain ⟨ds, ag, hdrops⟩ := hpre
    have hq0 := hdrops.state_eq
    have : q0.reasm = q.reasm := by rw [hq0]
    rw [this]; exact hinv6

/-- The `pre` events of an IPv6 arrival: nothing, one silent `expireReasm6` at `t`, or the owed queue's
settling. -/
theorem pre_of_arrival6
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {t : Nat} {init : Whole.State → Prop} {eff : U64}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {l pre : List Whole.Ev}
    (hpre : ArrivalPre6 mem c e4 e6 g4 g6 eff s s1 q q0 pre ∨
      IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s s1 q q0 pre) (heff : eff.val = t)
    {H : Whole.Hosts} (hH : H.now q = hostOf c e4 e6 g4 g6)
    (hrun : Machines.Rfc.Runs init (Whole.HostStep H ipChoices) l q) :
    Machines.Rfc.Runs init (Whole.HostStep H ipChoices) (l ++ pre) q0 ∧
    H.now q0 = hostOf c e4 e6 g4 g6 ∧
    (∀ e ∈ pre,
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
      (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t) ∧
    ((pre = [] ∧ s1.host.now.val = s.host.now.val) ∨ (pre ≠ [] ∧ s1.host.now.val = t)) ∧
    (q0.aged = q.aged ∨ q0.aged = t) := by
  rcases hpre with hpre | hpre
  · rcases hpre with ⟨rfl, rfl, rfl⟩ | ⟨ev0, rfl, hst, hb, ha, hu, hd, htm, hinv1, hinv61, hnow1, _, _⟩
    · exact ⟨by simpa using hrun, hH, (fun e he => by cases he), Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
    · have hr : ¬ ev0.Reconfig := fun hr => by
        rw [Whole.time_reconfig (H := .fixed (hostOf c e4 e6 g4 g6)) hr] at htm; cases htm
      exact ⟨Machines.Rfc.Runs.snoc hrun ((Whole.hostStep_iff hr).2 (by rw [hH]; exact hst)),
        by rw [Whole.step_now hst (Whole.not_setsHost_of_above_nil ha)]; exact hH, fun e he => by
        simp only [List.mem_singleton] at he; subst he; exact ⟨hb, ha, hu, hd, by rw [htm, heff]⟩,
        Or.inr ⟨by simp, by rw [hnow1, heff]⟩, IpLayerRuns.step_aged_at hst (Or.inr (by rw [htm, heff]))⟩
  · obtain ⟨h1, h1', h2, h3, _, h5⟩ := pre_of_settle hpre hH hrun
    exact ⟨h1, h1', h2, h3, h5⟩

end IpLayerTop
