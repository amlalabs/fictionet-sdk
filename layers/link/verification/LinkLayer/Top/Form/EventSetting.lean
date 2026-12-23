import LinkLayer.Top.Form.Normal
import LinkLayer.Top.Form.Rule

/-! # Which Link events are settings

A Link event is a setting when it writes what Link holds for the layers above on their word: a
direct call of the stack, or Link's own `address4` or `request`, which take an address call from
above. Every other event of Link's own form is no setting, the ones that change Link's IPv6
addresses by Link's own protocol included (`age`, `dadEnd`, `nd`).

A setting among Link's own events takes its call from above, so the history that crossed Link
holds that call. A history with no call from above logs no setting. -/

open Aeneas Aeneas.Std Result
open LinkLayerState (linkReading linkReading_eq_core)
open Machines Machines.Calls

set_option autoImplicit false

namespace LinkLayerForm

/-- A Link event that sets what Link holds for the layers above. Of Link's own events only
`address4` (the held IPv4 addresses) and `request` (the held IPv6 addresses), each taken from above
as a call. The direct calls of the stack are all settings: `directAddress4` (held IPv4 addresses),
`directSetIpv4Broadcasts` (the broadcasts), `directRequest6` (held IPv6 addresses),
`directSetAddress` (the hardware address), `directLearn4` (a neighbour told by the stack).

Three of Link's own events also write the held IPv6 addresses and are NOT settings:
* `dadEnd`: the end of Duplicate Address Detection, the protocol's own work on an address a setting installed.
* `age`: the lifetimes of an address a setting installed running down, the protocol's own work.
* `nd`: a Neighbor Discovery message taken in (a Router Advertisement, a defence), the protocol's own work. -/
@[simp] def LinkConfigEv.IsSetting : LinkConfigEv → Prop
  | .normal ev => (∃ rq, ev = .address4 rq) ∨ ∃ t rq own' reports, ev = .request t rq own' reports
  | .directAddress4 _ => True
  | .directSetIpv4Broadcasts _ => True
  | .directRequest6 _ _ _ _ => True
  | .directSetAddress _ => True
  | .directLearn4 _ _ _ => True

/-- The setting event that is the call `q`'s own: Link's `address4` with the request of an
`Address4` call as read, or Link's `request` with the request of an `Address` call as read. -/
def LinkConfigEv.IsCall (q : fictionet_interface_packets.LinkCall) : LinkConfigEv → Prop
  | .normal (.address4 rq) => _root_.Link.Calls.linkReading.above [] (.call q) = .address4 rq
  | .normal (.request _ rq _ _) => _root_.Link.Calls.linkReading.above [] (.call q) = .request rq
  | _ => False

/-- An event that is no setting is of Link's own form. -/
theorem LinkConfigEv.normal_of_not_setting {e : LinkConfigEv} (plain : ¬ e.IsSetting) :
    ∃ ev, e = LinkConfigEv.normal ev := by
  cases e with
  | normal ev => exact ⟨ev, rfl⟩
  | directAddress4 _ => exact (plain trivial).elim
  | directSetIpv4Broadcasts _ => exact (plain trivial).elim
  | directRequest6 _ _ _ _ => exact (plain trivial).elim
  | directSetAddress _ => exact (plain trivial).elim
  | directLearn4 _ _ _ => exact (plain trivial).elim

/-- Events none of which is a setting are all of Link's own form. -/
theorem linkEvents_normal_of_no_setting {es : List LinkConfigEv} (plain : ∀ e ∈ es, ¬ e.IsSetting) :
    ∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev :=
  fun e logged => LinkConfigEv.normal_of_not_setting (plain e logged)

/-- Events made from Link's own are of Link's own form. -/
theorem linkEvents_map_normal (es : List _root_.Link.Calls.Ev) :
    ∀ e ∈ es.map LinkConfigEv.normal, ∃ ev, e = LinkConfigEv.normal ev := by
  intro e logged
  obtain ⟨ev, -, rfl⟩ := List.mem_map.mp logged
  exact ⟨ev, rfl⟩

/-- No setting in either list, none in both. -/
theorem linkEvents_no_setting_append {a b : List LinkConfigEv} (first : ∀ e ∈ a, ¬ e.IsSetting)
    (next : ∀ e ∈ b, ¬ e.IsSetting) : ∀ e ∈ a ++ b, ¬ e.IsSetting :=
  fun e logged => (List.mem_append.mp logged).elim (first e) (next e)

/-- Link's rule kept under the reading of Link's layer is kept under the reading of the form. -/
theorem linkKept_core {cfg : _root_.Link.Calls.Config} {l : List LinkConfigEv} {h : LinkCrossed}
    (kept : Kept (linkConfigRfc cfg) linkReading l h) :
    Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading l h := by
  rw [linkReading_eq_core] at kept
  exact kept

/-- The record taken from below and its answer hold no call. -/
theorem linkUncalled_arrived (b : fictionet_interface_frames.Wire (Slice U8))
    (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device) :
    ∀ x ∈ (Ev.below b :: answer a : LinkCrossed), ∀ q, x ≠ Ev.above (.call q) := by
  cases a <;> simp [answer]

/-- What a pull hands over holds no call. -/
theorem linkUncalled_pulled (p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))) :
    ∀ x ∈ (pulled p : LinkCrossed), ∀ q, x ≠ Ev.above (.call q) := by
  cases p <;> simp [pulled]

/-- What a history gave from above is the reading of an item of it that came from above. -/
private theorem tookAbove_from {done more : LinkCrossed} {w : _root_.Link.Calls.Above}
    (took : w ∈ tookAbove _root_.Link.Calls.linkReading done more) :
    ∃ a, Ev.above a ∈ more ∧ w = _root_.Link.Calls.linkReading.above [] a := by
  induction more generalizing done with
  | nil => exact absurd took List.not_mem_nil
  | cons x rest ih =>
    have later_ : w ∈ tookAbove _root_.Link.Calls.linkReading (done ++ [x]) rest →
        ∃ a, Ev.above a ∈ x :: rest ∧ w = _root_.Link.Calls.linkReading.above [] a := fun later => by
      obtain ⟨a, inRest, read⟩ := ih later
      exact ⟨a, List.mem_cons_of_mem _ inRest, read⟩
    cases x with
    | above a =>
      have both : w ∈ [_root_.Link.Calls.linkReading.above [] a] ++
          tookAbove _root_.Link.Calls.linkReading (done ++ [.above a]) rest := took
      rcases List.mem_append.mp both with here | later
      · exact ⟨a, List.mem_cons_self, List.mem_singleton.mp here⟩
      · exact later_ later
    | _ =>
      have both : w ∈ [] ++ tookAbove _root_.Link.Calls.linkReading (done ++ [_]) rest := took
      exact later_ (by simpa using both)

/-- An address request read from above is the reading of an address call. -/
private theorem call_of_address4 {a : Asked (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
    fictionet_interface_packets.LinkCall} {rq : StackBoundary.Address4Request}
    (read : _root_.Link.Calls.Above.address4 rq = _root_.Link.Calls.linkReading.above [] a) : ∃ q, a = .call q := by
  cases a with
  | call q => exact ⟨q, rfl⟩
  | unit _ _ => simp [_root_.Link.Calls.linkReading] at read
  | request _ => simp [_root_.Link.Calls.linkReading] at read
  | refusal _ => simp [_root_.Link.Calls.linkReading] at read

private theorem call_of_request {a : Asked (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
    fictionet_interface_packets.LinkCall} {rq : StackBoundary.AddressRequest}
    (read : _root_.Link.Calls.Above.request rq = _root_.Link.Calls.linkReading.above [] a) : ∃ q, a = .call q := by
  cases a with
  | call q => exact ⟨q, rfl⟩
  | unit _ _ => simp [_root_.Link.Calls.linkReading] at read
  | request _ => simp [_root_.Link.Calls.linkReading] at read
  | refusal _ => simp [_root_.Link.Calls.linkReading] at read

/-- **A setting among Link's own events is a call from above.** The events `es` took from above
what the history `more` gave. A setting of Link's own form among them is then the own event of a
call that `more` holds. -/
theorem linkConfigAbove_setting_called {cfg : _root_.Link.Calls.Config} {es : List LinkConfigEv}
    {done more : LinkCrossed}
    (above : es.flatMap (linkConfigRfc cfg).above = tookAbove _root_.Link.Calls.linkReading done more) :
    ∀ e ∈ es, (∃ ev, e = LinkConfigEv.normal ev) → e.IsSetting → ∃ q, Ev.above (.call q) ∈ more ∧ e.IsCall q := by
  rintro _ logged ⟨ev, rfl⟩ set
  have set : (∃ rq, ev = .address4 rq) ∨ ∃ t rq own' reports, ev = .request t rq own' reports := set
  rcases set with ⟨rq, rfl⟩ | ⟨t, rq, own', reports, rfl⟩
  · have took : _root_.Link.Calls.Above.address4 rq ∈ tookAbove _root_.Link.Calls.linkReading done more := by
      rw [← above]
      exact List.mem_flatMap.mpr ⟨_, logged, by simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
    obtain ⟨a, inMore, read⟩ := tookAbove_from took
    obtain ⟨q, rfl⟩ := call_of_address4 read
    exact ⟨q, inMore, read.symm⟩
  · have took : _root_.Link.Calls.Above.request rq ∈ tookAbove _root_.Link.Calls.linkReading done more := by
      rw [← above]
      exact List.mem_flatMap.mpr ⟨_, logged, by simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
    obtain ⟨a, inMore, read⟩ := tookAbove_from took
    obtain ⟨q, rfl⟩ := call_of_request read
    exact ⟨q, inMore, read.symm⟩

/-- Between two states of Link's rule, the log longer by `es` and the history by `more`: a setting
of Link's own form in `es` is the own event of a call in `more`. -/
theorem linkConfigKept_setting_called {cfg : _root_.Link.Calls.Config} {l es : List LinkConfigEv}
    {h more : LinkCrossed}
    (before : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading l h)
    (after : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading (l ++ es) (h ++ more)) :
    ∀ e ∈ es, (∃ ev, e = LinkConfigEv.normal ev) → e.IsSetting → ∃ q, Ev.above (.call q) ∈ more ∧ e.IsCall q := by
  have above : es.flatMap (linkConfigRfc cfg).above = tookAbove _root_.Link.Calls.linkReading h more := by
    have whole := after.above
    rw [List.flatMap_append, before.above, tookAbove_append] at whole
    exact List.append_cancel_left whole
  exact linkConfigAbove_setting_called above

/-- **No call from above, no setting logged.** Between two states of Link's rule, the log longer
by events `es` of Link's own form and the history by `more` that holds no call: none of `es` is a
setting. -/
theorem linkConfigKept_logs_no_setting {cfg : _root_.Link.Calls.Config} {l es : List LinkConfigEv}
    {h more : LinkCrossed}
    (before : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading l h)
    (after : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading (l ++ es) (h ++ more))
    (normal : ∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev)
    (uncalled : ∀ x ∈ more, ∀ q, x ≠ Ev.above (.call q)) :
    ∀ e ∈ es, ¬ e.IsSetting := by
  intro e logged set
  obtain ⟨q, called, -⟩ := linkConfigKept_setting_called before after e logged (normal e logged) set
  exact uncalled _ called q rfl

/-- The same when the history is the same: nothing crossed, no setting logged. -/
theorem linkConfigKept_quiet_no_setting {cfg : _root_.Link.Calls.Config} {l es : List LinkConfigEv}
    {h : LinkCrossed}
    (before : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading l h)
    (after : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading (l ++ es) h)
    (normal : ∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev) :
    ∀ e ∈ es, ¬ e.IsSetting :=
  linkConfigKept_logs_no_setting (more := []) before (by rw [List.append_nil]; exact after) normal
    (fun _ none_ => absurd none_ List.not_mem_nil)

/-- The same for one call `q` taken and answered: every setting logged is the call's own event. -/
theorem linkConfigKept_logs_call {cfg : _root_.Link.Calls.Config} {l es : List LinkConfigEv}
    {h : LinkCrossed} {q : fictionet_interface_packets.LinkCall} {x : fictionet_interface_packets.LinkAnswer}
    (before : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading l h)
    (after : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading (l ++ es) (h ++ [.above (.call q), .up (.answer x)]))
    (normal : ∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev) :
    ∀ e ∈ es, e.IsSetting → e.IsCall q := by
  intro e logged set
  obtain ⟨q', called, own⟩ := linkConfigKept_setting_called before after e logged (normal e logged) set
  rcases List.mem_cons.mp called with here | rest
  · cases here
    exact own
  · rcases List.mem_cons.mp rest with other | empty
    · cases other
    · exact absurd empty List.not_mem_nil

#print axioms linkConfigAbove_setting_called
#print axioms linkConfigKept_logs_no_setting
#print axioms linkConfigKept_logs_call

end LinkLayerForm
