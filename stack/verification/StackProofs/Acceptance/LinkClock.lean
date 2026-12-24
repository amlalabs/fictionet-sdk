import StackProofs.Acceptance.LinkLeftOut

/-! # What the link does in a call is on the clock

`OnClock` and `AllDone` of the whole-stack statement for the link, under both forms the text asks (`linkRules`,
`linkDuties`), of the record without the ticks of the link's start. Each follows once the link layer's own form has
it of the whole log. -/

open Machines Machines.Calls LinkLayerForm StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {mtu : Aeneas.Std.U32} {medium : fictionet_layer_link.Medium}
  {k k' : StackDriven.LinkState} {start l es : List LinkConfigEv} {h h' : List PollLinkEv} {now : Nat}

/-- The ticks of the start are not later than `now`, so the clock of a call is the same with them and without. -/
private theorem clock_left_out {W : Type}
    {duties : Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up W _root_.Link.Calls.Down}
    (of_ : Duties s.link duties) (begun : (linkConfigRfc s.link).latest start ≤ now) :
    max now (duties.latest (l.map .of)) = max now ((linkConfigRfc s.link).latest (start ++ l)) := by
  rw [duties_latest of_, latest_append]
  omega

private theorem now_le (after : configuredLinkRelForMedium s.link mtu medium k' (start ++ l ++ es) h')
    (timed : (linkConfigRfc s.link).At (max now ((linkConfigRfc s.link).latest (start ++ l))) es) :
    k'.now.val ≤ max now ((linkConfigRfc s.link).latest (start ++ l)) := by
  rw [link_now after, latest_append]
  rcases latest_le_of_at timed with le | rfl
  · omega
  · simp only [Machines.Rfc.latest]; omega

/-- The link after a call at `now`, or at the last event on record if that is later. -/
theorem link_onClock (before : configuredLinkRelForMedium s.link mtu medium k (start ++ l) h) (quiet : NoAddressCall h)
    (after : configuredLinkRelForMedium s.link mtu medium k' (start ++ l ++ es) h') (quiet' : NoAddressCall h')
    (ticks : OnlyTicks start) (late : TaughtLate s.link (l ++ es)) (begun : (linkConfigRfc s.link).latest start ≤ now)
    (timed : (linkConfigRfc s.link).At (max now ((linkConfigRfc s.link).latest (start ++ l))) es)
    (onTime : OnTime (linkConfigRfc s.link) (start ++ l) es (max now ((linkConfigRfc s.link).latest (start ++ l)))
      (max now ((linkConfigRfc s.link).latest (start ++ l)))) :
    OnClock (linkRules s) (l.map .of) (es.map .of) now ∧ OnClock (linkDuties s) (l.map .of) (es.map .of) now := by
  have le : k.now.val ≤ max now ((linkConfigRfc s.link).latest (start ++ l)) := by rw [link_now before]; omega
  have le' := now_le after timed
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [clock_left_out linkForm_duties begun]; exact at_of timed
  · rw [clock_left_out linkForm_duties begun]
    exact onTime_left_out linkForm_duties before quiet after quiet' ticks late le le' onTime
  · rw [clock_left_out (linkDuties_duties s) begun]; exact at_of (c := s.link) timed
  · rw [clock_left_out (linkDuties_duties s) begun]
    exact onTime_left_out (linkDuties_duties s) before quiet after quiet' ticks late le le' onTime

/-- The link after a poll that left it nothing to do at `now`. -/
theorem link_allDone (before : configuredLinkRelForMedium s.link mtu medium k (start ++ l) h) (quiet : NoAddressCall h)
    (after : configuredLinkRelForMedium s.link mtu medium k' (start ++ l ++ es) h') (quiet' : NoAddressCall h')
    (ticks : OnlyTicks start) (late : TaughtLate s.link (l ++ es)) (begun : (linkConfigRfc s.link).latest start ≤ now)
    (timed : (linkConfigRfc s.link).At (max now ((linkConfigRfc s.link).latest (start ++ l))) es)
    (done : OnTime (linkConfigRfc s.link) (start ++ l) es (max now ((linkConfigRfc s.link).latest (start ++ l)) + 1)
      (max now ((linkConfigRfc s.link).latest (start ++ l)))) :
    AllDone (linkRules s) (l.map .of) (es.map .of) now ∧ AllDone (linkDuties s) (l.map .of) (es.map .of) now := by
  have le : k.now.val ≤ max now ((linkConfigRfc s.link).latest (start ++ l)) := by rw [link_now before]; omega
  have le' := Nat.le_succ_of_le (now_le after timed)
  unfold AllDone
  rw [clock_left_out linkForm_duties begun, clock_left_out (linkDuties_duties s) begun]
  exact ⟨onTime_left_out linkForm_duties before quiet after quiet' ticks late le le' done,
    onTime_left_out (linkDuties_duties s) before quiet after quiet' ticks late le le' done⟩

#print axioms link_onClock
#print axioms link_allDone

end StackAccept
