import LinkLayer.Effect.Entry
import LinkLayer.Lemmas.Arp.EmptySpaced

/-! # The calls that write the ARP table leave the link's clock and settings

Together with `StepKept`, whose steps move the clock as `ClockOn` says and keep the settings, this makes
any fact of the clock that `ClockOn` keeps, and any fact of the settings, one that every call keeps
(`clockKeeper`, `settingsKeeper`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {a b : ArrayLink}

/-- The link's clock and its settings. -/
def clockParts (s : ArrayLink) := (s.now, settingParts s)

private theorem clockParts_kept {changed : List LinkRecord.Part} (keep : LinkRecord.Keeps changed a b)
    (now : LinkRecord.Part.now ∉ changed := by decide) (mtu : LinkRecord.Part.deviceMtu ∉ changed := by decide)
    (room : LinkRecord.Part.broadcastsCapacity ∉ changed := by decide) : clockParts b = clockParts a := by
  simp only [clockParts, settingParts, keep.now now, keep.device_mtu mtu, keep.broadcasts_capacity room]

theorem clock_of_clockParts (same : clockParts b = clockParts a) : b.now = a.now := congrArg (·.1) same

theorem settings_of_clockParts (same : clockParts b = clockParts a) : settingParts b = settingParts a :=
  congrArg (·.2) same

private theorem remember_clockParts {i : Usize} (ran : Link.remember_neighbour Mem a i = ok b) : clockParts b = clockParts a := by
  cases (remember_neighbour_effect Mem a b i).mp ran
  rfl

theorem learn_clockParts {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool}
    (ran : Link.learn Mem a address mac now insert announced = ok (merged, b)) : clockParts b = clockParts a := by
  cases (learn_effect Mem a address mac now insert announced merged b).mp ran with
  | group _ | refused _ _ _ _ _ | full _ _ _ _ _ _ _ | locked _ _ _ _ _ _ _ => rfl
  | merged _ _ _ _ _ _ _ remember => exact (remember_clockParts remember :)
  | added _ _ _ _ _ _ _ _ _ _ _ remember => exact (remember_clockParts remember :)

theorem resolve4_clockParts {now : U64} {address : U32} (ran : Link.resolve4 Mem a now address = ok b) :
    clockParts b = clockParts a := by
  cases (resolve4_effect Mem a now address b).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => rfl
  | full _ _ _ _ _ _ _ _ _ ask => exact (clockParts_kept (ask_at_keeps_parts Mem ask) :)
  | taken _ _ _ _ _ _ tail =>
    cases tail with
    | noCredit _ _ _ _ => rfl
    | @write _ _ _ _ _ _ _ _ _ _ _ _ _ _ forget _ _ _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      exact (clockParts_kept (ask_at_keeps_parts Mem ask) :)

theorem arp_clockParts {now : U64} {p : Slice U8} (ran : Link.arp Mem a now p = ok b) : clockParts b = clockParts a := by
  cases (arp_effect Mem a now p b).mp ran with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _ | groupSender _ _ _ _ _
  | groupTarget _ _ _ _ _ _ => rfl
  | elsewhere _ _ _ _ _ _ merge _ => exact learn_clockParts merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have second : clockParts s2 = clockParts a := by
      cases add with
      | merged => exact learn_clockParts merge
      | added more => exact (learn_clockParts more).trans (learn_clockParts merge)
    cases answer with
    | other _ _ => exact second
    | request _ owe => exact (clockParts_kept (owe_keeps_parts Mem owe)).trans second

theorem fail_due_arp_clockParts {now : U64} (ran : Link.fail_due_arp Mem a now = ok b) : clockParts b = clockParts a :=
  fail_due_arp_preserves (P := fun s => clockParts s = clockParts a)
    (fun old queue => (clockParts_kept (queue_up_keeps_parts Mem queue)).trans old) (fun old _ _ _ => old) rfl ran

theorem request_header_clockParts {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (ran : Link.request_header Mem a = ok (o, b)) : clockParts b = clockParts a := by
  cases (request_header_effect Mem a o b).mp ran with
  | early _ => rfl
  | scanned _ failed scan =>
    exact (congrArg clockParts scan.frame).trans (fail_due_arp_clockParts failed :)

theorem write_request_clockParts {out out' : Slice U8} (ran : Link.write_request Mem a out = ok (b, out')) :
    clockParts b = clockParts a := by
  obtain ⟨at_, count, _, _, same, other⟩ := write_request_effect Mem ran
  by_cases last : at_ = count
  · rw [same last]
  · exact (clockParts_kept (other last).keeps :)

theorem destination_for_send_clockParts {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (ran : Link.destination_for_send Mem a hop = ok (o, b)) : clockParts b = clockParts a := by
  cases (destination_for_send_effect Mem _ _ _).mp ran with
  | kept => rfl
  | remembered _ _ remember => exact (remember_clockParts remember :)

private theorem broadcasts_loop_clockParts {at_ : Usize} (run : SetIpv4BroadcastsLoopRun Mem a at_ b) :
    clockParts b = clockParts a := by
  induction run with
  | done _ => rfl
  | @clear _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ forget _ _ _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    exact ih
  | keep _ _ _ _ _ _ ih => exact ih

theorem set_ipv4_broadcasts_clockParts {broadcasts : Slice U32}
    (ran : Link.set_ipv4_broadcasts Mem a broadcasts = ok b) : clockParts b = clockParts a := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect Mem a broadcasts b).mp ran
  have looped := broadcasts_loop_clockParts run.loopRun
  have trimmed := (trim_neighbours_effect Mem w.afterLoop w.afterTrim).mp run.trimCall
  rw [run.outEq]
  generalize w.afterTrim = afterTrim at trimmed
  cases trimmed
  exact looped

/-- Every step keeps a fact of the clock that `ClockOn` keeps. -/
theorem clockKeeper {R : U64 → Prop} (on : ∀ {before after : U64}, ClockOn before after → R before → R after) :
    Keeper fun s => R s.now where
  unch old _ step := on step.clock old
  dfs old run := clock_of_clockParts (destination_for_send_clockParts run) ▸ old
  resolve4 old run := clock_of_clockParts (resolve4_clockParts run) ▸ old
  requestHeader old run := clock_of_clockParts (request_header_clockParts run) ▸ old
  writeRequest old run := clock_of_clockParts (write_request_clockParts run) ▸ old
  failDueArp old _ run := clock_of_clockParts (fail_due_arp_clockParts run) ▸ old
  arp old run := clock_of_clockParts (arp_clockParts run) ▸ old

/-- Every step keeps a fact of the settings. -/
theorem settingsKeeper {R : U32 × Usize → Prop} : Keeper fun s => R (settingParts s) where
  unch old _ step := step.settings ▸ old
  dfs old run := settings_of_clockParts (destination_for_send_clockParts run) ▸ old
  resolve4 old run := settings_of_clockParts (resolve4_clockParts run) ▸ old
  requestHeader old run := settings_of_clockParts (request_header_clockParts run) ▸ old
  writeRequest old run := settings_of_clockParts (write_request_clockParts run) ▸ old
  failDueArp old _ run := settings_of_clockParts (fail_due_arp_clockParts run) ▸ old
  arp old run := settings_of_clockParts (arp_clockParts run) ▸ old

end LinkLayerArp
