import LinkLayer.Effect.Entry
import LinkLayer.Lemmas.Arp.EmptySpaced

/-! # The calls that write the ARP table leave the link's clock

Together with `StepKept`, whose steps move the clock as `ClockOn` says, this makes any fact of
the clock that `ClockOn` keeps one that every call keeps (`clockKeeper`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {a b : ArrayLink}

private theorem remember_clock {i : Usize} (ran : Link.remember_neighbour Mem a i = ok b) : b.now = a.now := by
  cases (remember_neighbour_effect Mem a b i).mp ran
  rfl

theorem learn_clock {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool}
    (ran : Link.learn Mem a address mac now insert announced = ok (merged, b)) : b.now = a.now := by
  cases (learn_effect Mem a address mac now insert announced merged b).mp ran with
  | group _ | refused _ _ _ _ _ | full _ _ _ _ _ _ _ | locked _ _ _ _ _ _ _ => rfl
  | merged _ _ _ _ _ _ _ remember => exact (remember_clock remember :)
  | added _ _ _ _ _ _ _ _ _ _ _ remember => exact (remember_clock remember :)

theorem resolve4_clock {now : U64} {address : U32} (ran : Link.resolve4 Mem a now address = ok b) :
    b.now = a.now := by
  cases (resolve4_effect Mem a now address b).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => rfl
  | full _ _ _ _ _ _ _ _ _ ask => exact (ask_at_keeps_parts Mem ask).now
  | taken _ _ _ _ _ _ tail =>
    cases tail with
    | noCredit _ _ _ _ => rfl
    | @write _ _ _ _ _ _ _ _ _ _ _ _ _ _ forget _ _ _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      exact (ask_at_keeps_parts Mem ask).now

theorem arp_clock {now : U64} {p : Slice U8} (ran : Link.arp Mem a now p = ok b) : b.now = a.now := by
  cases (arp_effect Mem a now p b).mp ran with
  | undecoded _ | refused _ _ _ _ | unaddressed _ _ _ _ _ | badSender _ _ | groupSender _ _ _ _ _
  | groupTarget _ _ _ _ _ _ => rfl
  | elsewhere _ _ _ _ _ _ merge _ => exact learn_clock merge
  | @toUs _ _ _ _ _ _ _ s1 s2 _ _ _ _ _ _ _ merge _ add answer =>
    have second : s2.now = a.now := by
      cases add with
      | merged => exact learn_clock merge
      | added more => exact (learn_clock more).trans (learn_clock merge)
    cases answer with
    | other _ _ => exact second
    | request _ owe => exact (owe_keeps_parts Mem owe).now.trans second

theorem fail_due_arp_clock {now : U64} (ran : Link.fail_due_arp Mem a now = ok b) : b.now = a.now :=
  fail_due_arp_preserves (P := fun s => s.now = a.now)
    (fun old queue => (queue_up_keeps_parts Mem queue).now.trans old) (fun old _ _ _ => old) rfl ran

theorem request_header_clock {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (ran : Link.request_header Mem a = ok (o, b)) : b.now = a.now := by
  cases (request_header_effect Mem a o b).mp ran with
  | early _ => rfl
  | scanned _ failed scan =>
    exact (congrArg (fun s : ArrayLink => s.now) scan.frame).trans (fail_due_arp_clock failed :)

theorem write_request_clock {out out' : Slice U8} (ran : Link.write_request Mem a out = ok (b, out')) :
    b.now = a.now := by
  obtain ⟨at_, count, _, _, same, other⟩ := write_request_effect Mem ran
  by_cases last : at_ = count
  · rw [same last]
  · exact (other last).keeps.now

theorem destination_for_send_clock {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (ran : Link.destination_for_send Mem a hop = ok (o, b)) : b.now = a.now := by
  cases (destination_for_send_effect Mem _ _ _).mp ran with
  | kept => rfl
  | remembered _ _ remember => exact (remember_clock remember :)

private theorem broadcasts_loop_clock {at_ : Usize} (run : SetIpv4BroadcastsLoopRun Mem a at_ b) :
    b.now = a.now := by
  induction run with
  | done _ => rfl
  | @clear _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ forget _ _ _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    exact ih
  | keep _ _ _ _ _ _ ih => exact ih

theorem set_ipv4_broadcasts_clock {broadcasts : Slice U32}
    (ran : Link.set_ipv4_broadcasts Mem a broadcasts = ok b) : b.now = a.now := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect Mem a broadcasts b).mp ran
  have looped := broadcasts_loop_clock run.loopRun
  have trimmed := (trim_neighbours_effect Mem w.afterLoop w.afterTrim).mp run.trimCall
  rw [run.outEq]
  generalize w.afterTrim = afterTrim at trimmed
  cases trimmed
  exact looped

/-- Every step keeps a fact of the clock that `ClockOn` keeps. -/
theorem clockKeeper {R : U64 → Prop} (on : ∀ {before after : U64}, ClockOn before after → R before → R after) :
    Keeper fun s => R s.now where
  unch old _ step := on step.clock old
  dfs old run := destination_for_send_clock run ▸ old
  resolve4 old run := resolve4_clock run ▸ old
  requestHeader old run := request_header_clock run ▸ old
  writeRequest old run := write_request_clock run ▸ old
  failDueArp old _ run := fail_due_arp_clock run ▸ old
  arp old run := arp_clock run ▸ old

end LinkLayerArp
