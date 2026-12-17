import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedKeepsEntry
import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedModel
import LinkLayer.Effect.Arp
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Learn
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.WriteRequest
import LinkLayer.Effect.Refused
import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Unblocked
import LinkLayer.Effect.Header
import LinkLayer.Effect.SetReceiveLimit
import LinkLayer.Effect.SetIpv4Broadcasts

/-! # No call of the Link changes the station's address

The steps that write the ARP table, and the calls that no composite entry point contains. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll.StationKeeps

theorem StationSame.later {a b : ArrayLink} (same : StationSame a b) : StationLater a b :=
  ⟨same.1, by rw [same.2.2]⟩

/-- A step that started from a Link with the same address and clock. -/
private theorem via {a b c : ArrayLink} (later : StationLater b c) (address : b.address = a.address := by rfl)
    (now : b.now = a.now := by rfl) : StationLater a c :=
  ⟨later.address.trans address, now ▸ later.now⟩

theorem advance_later {a b : ArrayLink} {now : U64} (run : Link.advance Mem a now = ok b) :
    StationLater a b := by
  rw [advance_eq, ok.injEq] at run
  subst run
  exact ⟨rfl, by show a.now.val ≤ (advancedNow a.now now).val; rw [advancedNow_val]; omega⟩

theorem remember_later {a b : ArrayLink} {slot : Usize}
    (run : Link.remember_neighbour Mem a slot = ok b) : StationLater a b := by
  rw [((remember_neighbour_effect Mem _ _ _).mp run).frame]
  exact ⟨rfl, Nat.le_refl _⟩

theorem learn_later {a b : ArrayLink} {address : U32} {neighbour : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool}
    (run : Link.learn Mem a address neighbour now insert announced = ok (merged, b)) : StationLater a b := by
  rw [((learn_effect Mem _ _ _ _ _ _ _ _).mp run).frame]
  exact ⟨rfl, Nat.le_refl _⟩

theorem destination_for_send_later {a b : ArrayLink} {hop : fictionet_core.addresses.Address}
    {o : Option (Std.Array U8 6#usize)} (run : Link.destination_for_send Mem a hop = ok (o, b)) :
    StationLater a b := by
  cases (destination_for_send_effect Mem _ _ _).mp run with
  | kept => exact .refl _
  | remembered _ _ remember => exact remember_later remember

private theorem ask_at_later {a b c : ArrayLink} {at_ : U64} (run : Link.ask_at Mem b at_ = ok c)
    (same : StationLater a b) : StationLater a c := same.trans (ask_at_station_same run).later

theorem resolve4_later {a b : ArrayLink} {now : U64} {address : U32}
    (run : Link.resolve4 Mem a now address = ok b) : StationLater a b := by
  cases (resolve4_effect Mem _ _ _ _).mp run with
  | group | failed | unaddressed | held => exact .refl _
  | full _ _ _ _ _ _ _ _ _ ask => exact ask_at_later ask ⟨rfl, Nat.le_refl _⟩
  | taken _ _ _ _ _ _ tail =>
    cases tail with
    | noCredit => exact .refl _
    | write _ _ _ _ forget _ _ _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      exact ask_at_later ask ⟨rfl, Nat.le_refl _⟩

theorem fail_due_arp_later {a b : ArrayLink} {now : U64} (run : Link.fail_due_arp Mem a now = ok b) :
    StationLater a b :=
  fail_due_arp_preserves (P := StationLater a)
    (fun old queued => old.trans (queue_up_station_same' queued).later)
    (fun old _ _ _ => old.trans ⟨rfl, Nat.le_refl _⟩) (.refl a) run

theorem request_header_later {a b : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : Link.request_header Mem a = ok (o, b)) : StationLater a b := by
  cases (request_header_effect Mem _ _ _).mp run with
  | early => exact .refl _
  | scanned _ fail scan =>
    refine (fail_due_arp_later fail).trans ?_
    rw [scan.frame]
    exact ⟨rfl, Nat.le_refl _⟩

theorem write_request_later {a b : ArrayLink} {out out' : Slice U8}
    (run : Link.write_request Mem a out = ok (b, out')) : StationLater a b := by
  obtain ⟨at_, count, _, _, none_, some_⟩ := write_request_effect Mem run
  by_cases same : at_ = count
  · rw [none_ same]; exact .refl _
  · have keeps := (some_ same).keeps
    exact ⟨keeps.address, by rw [keeps.now]⟩

private theorem answer_later {a b : ArrayLink} {d : fictionet_proto_link.arp.Decoded}
    {neighbour : Std.Array U8 6#usize} {sender target : U32}
    (answer : ArpAnswer Mem a d neighbour sender target b) : StationLater a b := by
  cases answer with
  | request _ owe => exact (owe_station_same owe).later
  | other => exact .refl _

theorem arp_later {a b : ArrayLink} {now : U64} {p : Slice U8} (run : Link.arp Mem a now p = ok b) :
    StationLater a b := by
  cases (arp_effect Mem _ _ _ _).mp run with
  | undecoded | refused | unaddressed | badSender | groupSender | groupTarget => exact .refl _
  | elsewhere _ _ _ _ _ _ merge _ => exact learn_later merge
  | toUs _ _ _ _ _ _ merge _ add answer =>
    refine (learn_later merge).trans ?_
    cases add with
    | merged => exact answer_later answer
    | added learn => exact (learn_later learn).trans (answer_later answer)

/-- Every step keeps the address and never turns the clock back. -/
theorem stationKeeper (start : ArrayLink) : Keeper (StationLater start) where
  unch := fun old same => old.trans same.later
  adv := fun old run => old.trans (advance_later run)
  dfs := fun old run => old.trans (destination_for_send_later run)
  resolve4 := fun old run => old.trans (resolve4_later run)
  requestHeader := fun old run => old.trans (request_header_later run)
  writeRequest := fun old run => old.trans (write_request_later run)
  failDueArp := fun old run => old.trans (fail_due_arp_later run)
  arp := fun old run => old.trans (arp_later run)

theorem prepare_header_later {a b : ArrayLink} {rq : fictionet_interface_packets.Frame U32}
    {answer : _} (run : Link.prepare_header Mem a rq = ok (answer, b)) : StationLater a b := by
  rcases prepare_header_frame Mem a b rq answer run with rfl | ⟨slot, remember⟩
  · exact .refl _
  · rw [remember.frame]; exact ⟨rfl, Nat.le_refl _⟩

theorem send_to_later {a b : ArrayLink} {rq : fictionet_interface_packets.Frame U32} {answer : SendTo}
    (run : Link.send_to Mem a rq = ok (answer, b)) : StationLater a b := by
  have again := run
  unfold Link.send_to at again
  obtain ⟨⟨planned, next⟩, prepared, _⟩ := Library.bind_ok_inv again
  cases (Library.ok_pair_inj ((send_to_header Mem a rq planned next prepared).1.symm.trans run)).2
  exact prepare_header_later prepared

theorem header_later {a b : ArrayLink} {rq : fictionet_interface_packets.Frame U32} {answer : _}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem a rq = ok (answer, b)) :
    StationLater a b := by
  have again := run
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at again
  obtain ⟨⟨planned, next⟩, prepared, _⟩ := Library.bind_ok_inv again
  cases (Library.ok_pair_inj ((send_to_header Mem a rq planned next prepared).2.symm.trans run)).2
  exact prepare_header_later prepared

theorem deferred_later {a b : ArrayLink} {now : U64}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem a now = ok b) :
    StationLater a b := by
  rw [deferred_eq, ok.injEq] at run
  subst run
  have moved := advance_later (advance_eq Mem a now)
  exact ⟨moved.address, moved.now⟩

theorem want_retry_later {a b : ArrayLink} {now : U64} {rq : fictionet_interface_packets.Frame U32}
    {answer : _}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem a now rq =
      ok (answer, b)) : StationLater a b := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at run
  obtain ⟨next, wanted, run⟩ := Library.bind_ok_inv run
  have kept := want_preserves (stationKeeper a) (.refl a) wanted
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · split at run <;> (cases (Library.ok_pair_inj run).2; exact kept)
  · cases (Library.ok_pair_inj run).2; exact kept

private theorem broadcasts_loop_later {a b : ArrayLink} {at_ : Usize}
    (run : SetIpv4BroadcastsLoopRun Mem a at_ b) : StationLater a b := by
  induction run with
  | done => exact .refl _
  | clear _ _ _ _ forget _ _ _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    exact via ih
  | keep _ _ _ _ _ _ ih => exact ih

theorem set_ipv4_broadcasts_later {a b : ArrayLink} {addresses : Slice U32}
    (run : Link.set_ipv4_broadcasts Mem a addresses = ok b) : StationLater a b := by
  obtain ⟨w, steps⟩ := (set_ipv4_broadcasts_effect Mem _ _ _).mp run
  have loop : StationLater a w.afterLoop := via (broadcasts_loop_later steps.loopRun)
  have trim : StationLater w.afterLoop w.afterTrim := by
    have again := steps.trimCall
    unfold Link.trim_neighbours at again
    obtain ⟨_, -, again⟩ := Library.bind_ok_inv again
    obtain ⟨_, -, again⟩ := Library.bind_ok_inv again
    rw [← Library.ok_inj again]
    exact ⟨rfl, Nat.le_refl _⟩
  rw [steps.outEq]
  have both := loop.trans trim
  exact ⟨both.address, both.now⟩

end StackGlue.Poll.StationKeeps
