import LinkLayer.Effect.Arp
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.Entry
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.WriteRequest
import LinkLayer.Inv.State.NewTick.Construction

/-! # The IPv4 steps and the look up of a row keep the link ready

With the steps that do not write the ARP table (`StepKept`), `linkReadyKeeper` has every step a call is made of. A new
link is ready, and a new list of broadcasts keeps it so. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerReady

theorem remember_ready {a b : ArrayLink} {slot : Usize} (ready : LinkReady a)
    (run : Link.remember_neighbour Mem a slot = ok b) : LinkReady b := by
  rw [((remember_neighbour_effect Mem _ _ _).mp run).frame]
  exact ready.unread

theorem learn_ready {a b : ArrayLink} {address : U32} {neighbour : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (ready : LinkReady a)
    (run : Link.learn Mem a address neighbour now insert announced = ok (merged, b)) : LinkReady b := by
  rw [((learn_effect Mem _ _ _ _ _ _ _ _).mp run).frame]
  exact ready.unread

theorem destination_for_send_ready {a b : ArrayLink} {hop : fictionet_core.addresses.Address}
    {o : Option (Std.Array U8 6#usize)} (ready : LinkReady a)
    (run : Link.destination_for_send Mem a hop = ok (o, b)) : LinkReady b := by
  cases (destination_for_send_effect Mem _ _ _).mp run with
  | kept => exact ready
  | remembered _ _ remember => exact remember_ready ready remember

theorem resolve4_ready {a b : ArrayLink} {now : U64} {address : U32} (ready : LinkReady a)
    (run : Link.resolve4 Mem a now address = ok b) : LinkReady b := by
  cases (resolve4_effect Mem _ _ _ _).mp run with
  | group | failed | unaddressed | held => exact ready
  | full _ _ _ _ _ _ _ _ _ ask => exact (ask_at_step_kept ask).ready ready.unread
  | taken _ _ _ _ _ _ tail =>
    cases tail with
    | noCredit => exact ready.unread
    | write _ _ _ _ forget _ _ _ ask =>
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      exact (ask_at_step_kept ask).ready ready.unread

theorem fail_due_arp_ready {a b : ArrayLink} {now : U64} (ready : LinkReady a)
    (run : Link.fail_due_arp Mem a now = ok b) : LinkReady b :=
  fail_due_arp_preserves (P := LinkReady)
    (fun {_ _ _ _ _ places} old queued =>
      (queue_up_step_kept queued fun _ => up_capacity_places places).ready old)
    (fun old _ _ _ => old.unread) ready run

theorem request_header_ready {a b : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} (ready : LinkReady a)
    (run : Link.request_header Mem a = ok (o, b)) : LinkReady b := by
  cases (request_header_effect Mem _ _ _).mp run with
  | early => exact ready
  | scanned _ fail scan =>
    rw [scan.frame]
    exact (fail_due_arp_ready ready fail).unread

theorem write_request_ready {a b : ArrayLink} {out out' : Slice U8} (ready : LinkReady a)
    (run : Link.write_request Mem a out = ok (b, out')) : LinkReady b := by
  obtain ⟨at_, count, _, _, none_, some_⟩ := write_request_effect Mem run
  by_cases same : at_ = count
  · rw [none_ same]; exact ready
  · have keep := (some_ same).keeps
    refine ready.unread ?_
    simp only [readyParts, keep.nd, keep.owed_start, keep.owed_len, keep.owed_up_start, keep.owed_up_len,
      keep.upward_notices]

private theorem answer_ready {a b : ArrayLink} {d : fictionet_proto_link.arp.Decoded}
    {neighbour : Std.Array U8 6#usize} {sender target : U32} (ready : LinkReady a)
    (answer : ArpAnswer Mem a d neighbour sender target b) : LinkReady b := by
  cases answer with
  | request _ owe => exact (owe_step_kept owe).ready ready
  | other => exact ready

theorem arp_ready {a b : ArrayLink} {now : U64} {p : Slice U8} (ready : LinkReady a)
    (run : Link.arp Mem a now p = ok b) : LinkReady b := by
  cases (arp_effect Mem _ _ _ _).mp run with
  | undecoded | refused | unaddressed | badSender | groupSender | groupTarget => exact ready
  | elsewhere _ _ _ _ _ _ merge _ => exact learn_ready ready merge
  | toUs _ _ _ _ _ _ merge _ add answer =>
    have merged := learn_ready ready merge
    cases add with
    | merged => exact answer_ready merged answer
    | added learn => exact answer_ready (learn_ready merged learn) answer

/-- Every step leaves a ready link ready. -/
theorem linkReadyKeeper : Keeper LinkReady where
  advance _ ready := ready.unread
  unch ready _ step := step.ready ready
  dfs := destination_for_send_ready
  resolve4 ready _ run := resolve4_ready ready run
  requestHeader := request_header_ready
  writeRequest := write_request_ready
  failDueArp ready _ run := fail_due_arp_ready ready run
  arp _ := arp_ready
  notice _ fewer ready := { ready with owed_up_len := fewer.trans ready.owed_up_len }

namespace LinkReady

/-- A new Link holds no address, owes nothing, and has streams to draw from. -/
theorem of_new {config : memory.Config} {arenas : ArrayArenas} {medium : Medium} {address : Std.Array U8 6#usize}
    {sources : Sources} {deviceMtu : U32} {link : ArrayLink}
    (ran : Link.new Mem config arenas medium address sources deviceMtu = ok (some link)) : LinkReady link := by
  cases link_new_to_run Mem config arenas medium address sources deviceMtu _ ran with
  | created layoutCall fitCall _ _ _ _ ndCall _ _ _ _ fields =>
    obtain ⟨w, run⟩ := nd_new_to_run Mem _ _ _ _ _ _ _ _ ndCall
    obtain ⟨_, into, seeded⟩ := LinkEffect.Nd.into_stream_spec sources.nd
    obtain rfl := Library.ok_inj (into.symm.trans run.intoStream)
    obtain ⟨_, _, sampled, drawn⟩ := LinkEffect.Nd.sample_from_spec w.stream nd.REACHABLE_TIME_MS
      (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.numBits, UScalarTy.numBits]) seeded
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (sampled.symm.trans run.sampleCall)
    obtain ⟨_, dad, nonces⟩ := LinkEffect.Nd.dad_into_stream_spec sources.dad
    obtain rfl := Library.ok_inj (dad.symm.trans run.dadIntoStream)
    have none : link.nd.own_len.val = 0 := by rw [fields.ndEq, run.ownLenEq]; rfl
    exact {
      own_len := by omega
      own_distinct := by rw [none]; exact List.nodup_nil
      dad_transmits := by rw [fields.ndEq, run.dadTransmitsEq]; simp [nd.DUP_ADDR_DETECT_TRANSMITS]
      owed_start := by rw [fields.owedStartEq]; decide
      owed_len := by rw [fields.owedLenEq]; decide
      owed_up_start := by rw [fields.owedUpStartEq]; decide
      owed_up_len := by rw [fields.owedUpLenEq]; decide
      upward_notices := by rw [fields.upwardNoticesEq]; exact upward_notices_le_of_fit layoutCall fitCall
      random := by rw [fields.ndEq, run.randomEq]; exact drawn.ok
      nonces := by rw [fields.ndEq, run.noncesEq]; exact nonces
      retrans := by rw [fields.ndEq, run.retransEq]; simp [nd.RETRANS_TIMER_MS] }

private theorem broadcasts_loop_ready {a b : ArrayLink} {at_ : Usize}
    (run : SetIpv4BroadcastsLoopRun Mem a at_ b) (ready : LinkReady a) : LinkReady b := by
  induction run with
  | done => exact ready
  | @clear _ start _ _ _ _ _ _ _ _ _ _ _ forgot _ _ _ forget _ _ _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    have begun : LinkReady start := by rw [forgot.frame]; exact ready.unread
    exact ih begun.unread
  | keep _ forgot _ _ _ _ _ ih => exact ih (by rw [forgot.frame]; exact ready.unread)

theorem set_ipv4_broadcasts {a b : ArrayLink} {addresses : Slice U32} (ready : LinkReady a)
    (ran : Link.set_ipv4_broadcasts Mem a addresses = ok b) : LinkReady b := by
  obtain ⟨w, steps⟩ := (set_ipv4_broadcasts_effect Mem _ _ _).mp ran
  have looped : LinkReady w.afterLoop := broadcasts_loop_ready steps.loopRun ready.unread
  have trimmed := (trim_neighbours_effect Mem w.afterLoop w.afterTrim).mp steps.trimCall
  rw [steps.outEq]
  generalize w.afterTrim = afterTrim at trimmed
  cases trimmed
  exact looped.unread

end LinkReady

end LinkLayerReady
