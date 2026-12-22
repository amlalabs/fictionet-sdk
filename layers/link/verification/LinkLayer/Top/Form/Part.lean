import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Top.Form.Normal

/-! # `Link.Calls.rfc` is the form's part with no setting event

A log with no setting event is a log of `Link.Calls.rfc`, event for event, and
the form says of it what `Link.Calls.rfc` says: what is allowed, what is
finished, what crossed each side and when. A log that `Link.Calls.rfc` can still
finish, the form can. The converse is false in general: the form may finish a log
with setting events, and `Link.Calls.rfc` has none. A station configured with a group
hardware address owes an ARP reply no frame can carry, until its address is set. -/

open Aeneas Aeneas.Std Result
open LinkLayerState LinkDriven

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config}

/-- No event of the log changes a setting. -/
def NoSetting (l : List LinkConfigEv) : Prop := ∀ e ∈ l, ∃ ev, e = .normal ev

/-- A log with no setting event is one log of `Link.Calls.rfc`. -/
theorem noSetting_iff {l : List LinkConfigEv} :
    NoSetting l ↔ ∃ l' : List _root_.Link.Calls.Ev, l = l'.map .normal := by
  constructor
  · intro all
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons e rest ih =>
      obtain ⟨ev, rfl⟩ := all e List.mem_cons_self
      obtain ⟨rest', rfl⟩ := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
      exact ⟨ev :: rest', rfl⟩
  · rintro ⟨l', rfl⟩ e he
    obtain ⟨ev, -, rfl⟩ := List.mem_map.mp he
    exact ⟨ev, rfl⟩

/-- A run with no setting event keeps the settings it started with, and its
state is the one `Link.Calls.Step` reaches. -/
theorem runs_normal {l : List _root_.Link.Calls.Ev} {cs : LinkConfigState}
    (run : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (l.map .normal) cs) :
    ∃ q, cs = ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ ∧
      Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c₀) (_root_.Link.Calls.Step c₀) l q := by
  induction l using List.reverseRecOn generalizing cs with
  | nil => exact ⟨_, LinkLayerProgress.runs_nil_eq run, .nil rfl⟩
  | append_singleton l e ih =>
    rw [List.map_append] at run
    obtain ⟨mid, first, last⟩ := LinkLayerProgress.runs_split_append run
    obtain ⟨q, rfl, before⟩ := ih first
    obtain ⟨after, step, rest⟩ := LinkLayerProgress.runs_cons_split last
    cases LinkLayerProgress.runs_nil_eq rest
    obtain ⟨step, broadcasts, address⟩ := step
    rw [effectiveConfig_start] at step
    obtain ⟨_, _, q'⟩ := cs
    cases broadcasts
    cases address
    exact ⟨q', rfl, .snoc before step⟩

/-- The form allows a log with no setting event exactly when `Link.Calls.rfc` does. -/
theorem allowed_normal_iff {l : List _root_.Link.Calls.Ev} :
    (linkConfigRfc c₀).Allowed (l.map .normal) ↔ (_root_.Link.Calls.rfc c₀).Allowed l := by
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨q, -, run⟩ := runs_normal run
    exact ⟨q, run⟩
  · rintro ⟨q, run⟩
    exact ⟨_, linkConfigRuns_of_normal run⟩

/-- Such a log is finished in the form exactly when it is in `Link.Calls.rfc`. -/
theorem finished_normal_iff {l : List _root_.Link.Calls.Ev} :
    (linkConfigRfc c₀).Finished (l.map .normal) ↔ (_root_.Link.Calls.rfc c₀).Finished l := by
  constructor
  · rintro ⟨_, run, done⟩
    obtain ⟨q, rfl, old⟩ := runs_normal run
    exact ⟨q, old, by simpa only [effectiveConfig_start] using done⟩
  · rintro ⟨q, run, done⟩
    exact ⟨_, linkConfigRuns_of_normal run, by simpa only [effectiveConfig_start] using done⟩

/-- An event of `Link.Calls.rfc` takes, gives, times, defers and waits in the
form as it does there. -/
theorem event_normal (e d : _root_.Link.Calls.Ev) :
    (linkConfigRfc c₀).below (.normal e) = (_root_.Link.Calls.rfc c₀).below e ∧
    (linkConfigRfc c₀).above (.normal e) = (_root_.Link.Calls.rfc c₀).above e ∧
    (linkConfigRfc c₀).up (.normal e) = (_root_.Link.Calls.rfc c₀).up e ∧
    (linkConfigRfc c₀).down (.normal e) = (_root_.Link.Calls.rfc c₀).down e ∧
    (linkConfigRfc c₀).time (.normal e) = (_root_.Link.Calls.rfc c₀).time e ∧
    ((linkConfigRfc c₀).Defers (.normal e) ↔ (_root_.Link.Calls.rfc c₀).Defers e) ∧
    ((linkConfigRfc c₀).Waits (.normal d) (.normal e) ↔ (_root_.Link.Calls.rfc c₀).Waits d e) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, Iff.rfl⟩
  constructor
  · rintro ⟨t, same⟩
    cases same
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩

/-- Which arrivals may be left untaken does not change, whatever the log. -/
theorem controlOnly_eq (l : List LinkConfigEv) (l' : List _root_.Link.Calls.Ev) :
    (linkConfigRfc c₀).controlOnly l = (_root_.Link.Calls.rfc c₀).controlOnly l' := rfl

/-- What crossed is kept by a log with no setting event in the form exactly when
`Link.Calls.rfc` keeps it. -/
theorem kept_normal_iff {l : List _root_.Link.Calls.Ev} {h : LinkCrossed} :
    Machines.Calls.Kept (linkConfigRfc c₀) linkReading (l.map .normal) h ↔
      Machines.Calls.Kept (_root_.Link.Calls.rfc c₀) linkReading l h := by
  refine ⟨fun kept => ?_, linkConfigKept_of_normal⟩
  exact
    { allowed := allowed_normal_iff.mp kept.allowed
      below := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using kept.below
      above := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using kept.above
      up := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeUp, List.flatMap_map] using kept.up
      down := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeDown, List.flatMap_map] using kept.down }

/-- A log `Link.Calls.rfc` can still finish from `t`, the form can. -/
theorem recoverable_of_normal {l : List _root_.Link.Calls.Ev} {t : Nat}
    (can : (_root_.Link.Calls.rfc c₀).Recoverable l t) :
    (linkConfigRfc c₀).Recoverable (l.map .normal) t := by
  obtain ⟨ext, own, later, done⟩ := can
  refine ⟨ext.map .normal, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he
    exact own ev hev
  · intro e he
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he
    exact later ev hev
  · rw [← List.map_append]
    exact finished_normal_iff.mpr done

end LinkLayerForm
