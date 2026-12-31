import LinkLayer.Effect.Entry
import LinkLayer.Lemmas.Arp.EmptyCleared
import LinkLayer.Top.Broadcasts

/-! # The calls that write the ARP table leave the link's clock, settings, directed broadcasts and IPv4 addresses

Together with `StepKept`, whose steps keep the clock and the settings, this makes
any fact of the clock that `Link::advance` keeps, and any fact of the settings and the directed broadcasts, one that
every step keeps (`clockKeeper`, `heldKeeper`), and any fact of the IPv4 addresses one that every step but
`Link::address4` keeps (`addressKeeper`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State}

/-- The link's clock, its settings, its directed broadcasts and its IPv4 addresses. -/
def clockParts (s : lm.State) := (s.now, heldParts s, addressParts s)

private theorem clockParts_kept {changed : List LinkRecord.Part} (keep : LinkRecord.Keeps changed a b)
    (now : LinkRecord.Part.now ∉ changed := by decide) (mtu : LinkRecord.Part.deviceMtu ∉ changed := by decide)
    (room : LinkRecord.Part.broadcastsCapacity ∉ changed := by decide)
    (notices : LinkRecord.Part.upwardNotices ∉ changed := by decide)
    (station : LinkRecord.Part.address ∉ changed := by decide)
    (medium : LinkRecord.Part.medium ∉ changed := by decide)
    (list : LinkRecord.Part.ipv4Broadcasts ∉ changed := by decide)
    (count : LinkRecord.Part.broadcastsLen ∉ changed := by decide)
    (own : LinkRecord.Part.addresses ∉ changed := by decide)
    (used : LinkRecord.Part.addressesLen ∉ changed := by decide) : clockParts b = clockParts a := by
  simp only [clockParts, heldParts, settingParts, broadcastParts, addressParts, keep.now now, keep.device_mtu mtu,
    keep.broadcasts_capacity room, keep.upward_notices notices, keep.address station, keep.medium medium,
    keep.ipv4_broadcasts list, keep.broadcasts_len count,
    keep.addresses own, keep.addresses_len used]

theorem clock_of_clockParts (same : clockParts b = clockParts a) : b.now = a.now := congrArg (·.1) same

theorem held_of_clockParts (same : clockParts b = clockParts a) : heldParts b = heldParts a := congrArg (·.2.1) same

theorem addresses_of_clockParts (same : clockParts b = clockParts a) : addressParts b = addressParts a :=
  congrArg (·.2.2) same

theorem broadcasts_of_clockParts (same : clockParts b = clockParts a) : broadcastParts b = broadcastParts a :=
  congrArg (·.2.1.2) same

private theorem remember_clockParts {i : Usize} (ran : Link.remember_neighbour lm.mem a i = ok b) : clockParts b = clockParts a := by
  cases (remember_neighbour_effect lm.mem a b i).mp ran
  rfl

theorem merge_clockParts {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool}
    (ran : Link.merge lm.mem a address mac now insert announced = ok (merged, b)) : clockParts b = clockParts a := by
  cases (merge_effect lm.mem a address mac now insert announced merged b).mp ran with
  | group _ | refused _ _ _ _ _ | locked _ _ _ _ _ _ _ => rfl
  | full _ _ _ _ _ forget _ _ => rw [((forget_failure_effect lm.mem _ _ _).mp forget).frame]; rfl
  | merged _ _ _ _ _ _ _ _ _ remember => exact (remember_clockParts remember :)
  | added _ _ _ _ _ forget _ _ _ _ _ _ remember =>
    refine (remember_clockParts remember :).trans ?_
    rw [((forget_failure_effect lm.mem _ _ _).mp forget).frame]
    rfl

theorem resolve4_clockParts {now : U64} {address : U32} (ran : Link.resolve4 lm.mem a now address = ok b) :
    clockParts b = clockParts a := by
  have hdue : ∀ {s1}, Resolve4Due lm.mem a now s1 → clockParts s1 = clockParts a := fun due => by
    cases due with
    | skip => rfl
    | fail _ h => exact clockParts_kept (fail_due_arp_keeps_parts lm.mem h)
  cases (resolve4_effect lm.mem a now address b).mp ran with
  | group _ => rfl
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact hdue due
  | full _ _ _ _ _ _ _ _ _ ask due =>
    have h1 := hdue due
    exact (clockParts_kept (ask_at_keeps_parts lm.mem ask)).trans h1
  | taken _ _ _ _ _ _ tail due =>
    have h1 := hdue due
    cases tail with
    | noCredit _ _ _ _ => exact h1
    | @write _ _ _ _ _ _ _ _ _ _ _ _ _ _ forget _ _ _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      exact (clockParts_kept (ask_at_keeps_parts lm.mem ask)).trans h1

theorem arp_clockParts {now : U64} {p : Slice U8} (ran : Link.arp lm.mem a now p = ok b) : clockParts b = clockParts a := by
  cases (arp_effect lm.mem a now p b).mp ran with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _ | groupSender _ _ _ _ _
  | groupTarget _ _ _ _ _ _ => rfl
  | elsewhere _ _ _ _ _ _ merge _ => exact merge_clockParts merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have second : clockParts s2 = clockParts a := by
      cases add with
      | merged => exact merge_clockParts merge
      | added more => exact (merge_clockParts more).trans (merge_clockParts merge)
    cases answer with
    | other _ _ => exact second
    | request _ owe => exact (clockParts_kept (owe_keeps_parts lm.mem owe)).trans second

theorem fail_due_arp_clockParts {now : U64} (ran : Link.fail_due_arp lm.mem a now = ok b) : clockParts b = clockParts a :=
  fail_due_arp_preserves (P := fun s => clockParts s = clockParts a)
    (fun old queue => (clockParts_kept (queue_up_keeps_parts lm.mem queue)).trans old) (fun old _ _ _ => old) rfl ran

theorem request_header_clockParts {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (ran : Link.request_header lm.mem a = ok (o, b)) : clockParts b = clockParts a := by
  cases (request_header_effect lm.mem a o b).mp ran with
  | early _ => rfl
  | scanned _ failed scan =>
    exact (congrArg clockParts scan.frame).trans (fail_due_arp_clockParts failed :)

theorem write_request_clockParts {out out' : Slice U8} (ran : Link.write_request lm.mem a out = ok (b, out')) :
    clockParts b = clockParts a := by
  obtain ⟨at_, count, _, _, same, other⟩ := write_request_effect lm.mem ran
  by_cases last : at_ = count
  · rw [same last]
  · exact (clockParts_kept (other last).keeps :)

theorem destination_for_send_clockParts {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (ran : Link.destination_for_send lm.mem a hop = ok (o, b)) : clockParts b = clockParts a := by
  cases (destination_for_send_effect lm.mem _ _ _).mp ran with
  | kept => rfl
  | remembered _ _ remember => exact (remember_clockParts remember :)

/-- A new list of broadcasts leaves the clock and the settings. -/
theorem set_ipv4_broadcasts_settings {broadcasts : Slice U32}
    (ran : Link.set_ipv4_broadcasts lm.mem a broadcasts = ok b) : b.now = a.now ∧ settingParts b = settingParts a := by
  rw [LinkLayerTop.set_ipv4_broadcasts_frame ran]
  exact ⟨rfl, rfl⟩

/-- Every step keeps a fact of the clock that the clock's move to a time keeps. -/
theorem clockKeeper {R told : U64 → Prop} (on : ∀ {clock now : U64}, told now → R clock → R (advancedNow clock now)) :
    Keeper (lm := lm) (fun s => R s.now) (told := told) where
  advance time old := on time old
  unch old _ step := step.clock ▸ old
  dfs old run := clock_of_clockParts (destination_for_send_clockParts run) ▸ old
  resolve4 old _ run := clock_of_clockParts (resolve4_clockParts run) ▸ old
  requestHeader old run := clock_of_clockParts (request_header_clockParts run) ▸ old
  writeRequest old run := clock_of_clockParts (write_request_clockParts run) ▸ old
  failDueArp old _ run := clock_of_clockParts (fail_due_arp_clockParts run) ▸ old
  arp _ old run := clock_of_clockParts (arp_clockParts run) ▸ old
  notice _ _ old := old

/-- Every step keeps a fact of the settings and the directed broadcasts. -/
theorem heldKeeper {R : lm.State → Prop}
    (reads : ∀ {a b : lm.State}, heldParts b = heldParts a → R a → R b) : Keeper R where
  advance {a _} _ old := reads (a := a) rfl old
  unch old _ step := reads step.held old
  dfs old run := reads (held_of_clockParts (destination_for_send_clockParts run)) old
  resolve4 old _ run := reads (held_of_clockParts (resolve4_clockParts run)) old
  requestHeader old run := reads (held_of_clockParts (request_header_clockParts run)) old
  writeRequest old run := reads (held_of_clockParts (write_request_clockParts run)) old
  failDueArp old _ run := reads (held_of_clockParts (fail_due_arp_clockParts run)) old
  arp _ old run := reads (held_of_clockParts (arp_clockParts run)) old
  notice {a _} _ _ old := reads (a := a) rfl old

/-- Every step but `Link::address4` keeps a fact of the IPv4 addresses. -/
theorem addressKeeper {R : lm.State → Prop}
    (reads : ∀ {a b : lm.State}, addressParts b = addressParts a → R a → R b) : Keeper R (moved := False) where
  advance {a _} _ old := reads (a := a) rfl old
  unch old _ step := reads step.own old
  dfs old run := reads (addresses_of_clockParts (destination_for_send_clockParts run)) old
  resolve4 old _ run := reads (addresses_of_clockParts (resolve4_clockParts run)) old
  requestHeader old run := reads (addresses_of_clockParts (request_header_clockParts run)) old
  writeRequest old run := reads (addresses_of_clockParts (write_request_clockParts run)) old
  failDueArp old _ run := reads (addresses_of_clockParts (fail_due_arp_clockParts run)) old
  arp _ old run := reads (addresses_of_clockParts (arp_clockParts run)) old
  notice {a _} _ _ old := reads (a := a) rfl old

end LinkLayerArp
