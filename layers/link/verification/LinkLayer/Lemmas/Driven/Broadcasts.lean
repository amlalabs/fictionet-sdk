import LayerRfc
import RfcFormLinkCalls
import RfcFormLinkReading

/-! # The link spec with the directed broadcasts set

`rfc/link` reads the interface's IPv4 directed broadcasts from its
configuration (`Station.Config.ipv4Broadcasts`), not from its state. Setting
them (`Link::set_ipv4_broadcasts`) moves the link to the spec at the
configuration with the new list (`withBroadcasts`). A log of events that took
no frame from below, made none down and took no refusal from above
(`QuietEv`) runs and is kept the same under both configurations: of the
events it can hold only the station's `flush` and `forget` read the station's
configuration, and they read its timeout alone. What crossed when only API
calls went in and only API answers and records went up (`CallsOnly`) is
such a log. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace LinkDriven

/-- The link spec's configuration `c` with the directed broadcasts `bs`. -/
def withBroadcasts (c : _root_.Link.Calls.Config) (bs : List _root_.Link.Bytes) :
    _root_.Link.Calls.Config :=
  { c with station := { c.station with ipv4Broadcasts := bs } }

/-- An event that takes no frame from below, makes none down and is no
refusal from above. -/
def QuietEv (c : _root_.Link.Calls.Config) (e : _root_.Link.Calls.Ev) : Prop :=
  (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
    _root_.Link.Calls.Above.taken ∉ (_root_.Link.Calls.rfc c).above e

/-- A step that is quiet is the same step under any directed broadcasts. -/
theorem step_withBroadcasts {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (bs : List _root_.Link.Bytes) (quiet : QuietEv c e)
    (step : _root_.Link.Calls.Step c q e q') :
    _root_.Link.Calls.Step (withBroadcasts c bs) q e q' := by
  obtain ⟨below, down, taken⟩ := quiet
  cases e
  all_goals try exact step
  case station se =>
    cases se with
    | flush t en a => exact step
    | forget en a => exact step
    | taken => exact absurd (List.mem_singleton_self _) taken
    | bad => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at below
    | ip => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at below
    | arp => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at below
    | arpBad => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at below
    | arpIgnored => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at below
    | reply => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at down
    | request => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at down
    | send => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at down

/-- A run of quiet events is the same run under any directed broadcasts. -/
theorem runs_withBroadcasts {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {q : _root_.Link.Calls.State} (bs : List _root_.Link.Bytes)
    (quiet : ∀ e ∈ l, QuietEv c e)
    (run : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) :
    Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial (withBroadcasts c bs))
      (_root_.Link.Calls.Step (withBroadcasts c bs)) l q := by
  induction run with
  | nil start => exact .nil start
  | snoc run step ih =>
    exact .snoc (ih fun e he => quiet e (List.mem_append_left _ he))
      (step_withBroadcasts bs (quiet _ (List.mem_append_right _ (List.mem_singleton_self _))) step)

/-- A kept log of quiet events is kept under any directed broadcasts. -/
theorem kept_withBroadcasts {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (bs : List _root_.Link.Bytes) (quiet : ∀ e ∈ l, QuietEv c e)
    (kept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h) :
    Machines.Calls.Kept (_root_.Link.Calls.rfc (withBroadcasts c bs))
      _root_.Link.Calls.linkReading l h := by
  obtain ⟨q, run⟩ := kept.allowed
  exact { allowed := ⟨q, runs_withBroadcasts bs quiet run⟩
          below := kept.below
          above := kept.above
          up := kept.up
          down := kept.down }

/-- What crossed is API calls from above and what went up. -/
def CallsOnly
    (h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) : Prop :=
  ∀ x ∈ h, (∃ q, x = .above (.call q)) ∨ (∃ t, x = .up t)

section CallsOnly

variable
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}

private theorem tookBelow_callsOnly (done : List (Machines.Calls.Ev
      (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) (calls : CallsOnly h) :
    Machines.Calls.tookBelow _root_.Link.Calls.linkReading done h = [] := by
  induction h generalizing done with
  | nil => rfl
  | cons x xs ih =>
    have rest : CallsOnly xs := fun y hy => calls y (List.mem_cons_of_mem _ hy)
    rcases calls x List.mem_cons_self with ⟨q, rfl⟩ | ⟨t, rfl⟩ <;>
      simp [Machines.Calls.tookBelow, ih _ rest]

private theorem tookAbove_callsOnly (done : List (Machines.Calls.Ev
      (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) (calls : CallsOnly h) :
    _root_.Link.Calls.Above.taken ∉ Machines.Calls.tookAbove _root_.Link.Calls.linkReading done h := by
  induction h generalizing done with
  | nil => simp [Machines.Calls.tookAbove]
  | cons x xs ih =>
    have rest : CallsOnly xs := fun y hy => calls y (List.mem_cons_of_mem _ hy)
    rcases calls x List.mem_cons_self with ⟨q, rfl⟩ | ⟨t, rfl⟩
    · simp only [Machines.Calls.tookAbove, List.mem_append, not_or]
      refine ⟨?_, ih _ rest⟩
      simp only [_root_.Link.Calls.linkReading, List.mem_singleton]
      cases q with
      | Address4 r => cases r <;> simp
      | Address r => cases r <;> simp
      | _ => simp
    · simp only [Machines.Calls.tookAbove, List.nil_append]
      exact ih _ rest

private theorem downs_callsOnly (calls : CallsOnly h) : Machines.Calls.downs h = [] := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    have rest : CallsOnly xs := fun y hy => calls y (List.mem_cons_of_mem _ hy)
    rcases calls x List.mem_cons_self with ⟨q, rfl⟩ | ⟨t, rfl⟩ <;>
      simpa [Machines.Calls.downs, Machines.Calls.Ev.asDown] using ih rest

/-- A kept log of what crossed when only API calls went in is quiet. -/
theorem quiet_of_callsOnly {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    (kept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h)
    (calls : CallsOnly h) : ∀ e ∈ l, QuietEv c e := by
  intro e he
  have below := kept.below
  rw [tookBelow_callsOnly [] calls, List.flatMap_eq_nil_iff] at below
  have down := kept.down
  rw [downs_callsOnly calls, List.forall₂_nil_left_iff] at down
  have above := kept.above
  have notTaken := tookAbove_callsOnly [] calls
  rw [← above] at notTaken
  refine ⟨below e he, ?_, fun t => notTaken (List.mem_flatMap.mpr ⟨e, he, t⟩)⟩
  exact List.flatMap_eq_nil_iff.mp down e he

end CallsOnly

end LinkDriven
