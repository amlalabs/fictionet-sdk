import LinkLayer.Effect.Arp
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.Entry
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.WriteRequest
import LinkLayer.Inv.State.NewTick.Construction
import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Top.Broadcasts

/-! # The IPv4 steps and the look up of a row keep the link ready

With the steps that do not write the ARP table (`StepKept`), `linkReadyKeeper` has every step a call is made of. A new
link is ready, and a new list of broadcasts keeps it so. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerReady

variable {lm : _root_.Link.Calls.LinkMemory}

theorem remember_ready {a b : lm.State} {slot : Usize} (ready : LinkReady a)
    (run : Link.remember_neighbour lm.mem a slot = ok b) : LinkReady b := by
  rw [((remember_neighbour_effect lm.mem _ _ _).mp run).frame]
  exact ready.unread

theorem merge_ready {a b : lm.State} {address : U32} {neighbour : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (ready : LinkReady a)
    (run : Link.merge lm.mem a address neighbour now insert announced = ok (merged, b)) : LinkReady b :=
  ready.table (merge_places run) (by rw [((merge_effect lm.mem _ _ _ _ _ _ _ _).mp run).frame]; rfl)

theorem destination_for_send_ready {a b : lm.State} {hop : fictionet_core.addresses.Address}
    {o : Option (Std.Array U8 6#usize)} (ready : LinkReady a)
    (run : Link.destination_for_send lm.mem a hop = ok (o, b)) : LinkReady b := by
  cases (destination_for_send_effect lm.mem _ _ _).mp run with
  | kept => exact ready
  | remembered _ _ remember => exact remember_ready ready remember

theorem fail_due_arp_ready {a b : lm.State} {now : U64} (ready : LinkReady a)
    (run : Link.fail_due_arp lm.mem a now = ok b) : LinkReady b :=
  fail_due_arp_preserves (P := LinkReady)
    (fun {_ _ _ _ _ places} old queued =>
      (queue_up_step_kept queued fun _ => up_capacity_places places).ready old)
    (fun old _ _ write => old.table (row_written_places write _)) ready run

theorem resolve4_ready {a b : lm.State} {now : U64} {address : U32} (ready : LinkReady a)
    (run : Link.resolve4 lm.mem a now address = ok b) : LinkReady b := by
  have hdue : ∀ {s1}, Resolve4Due lm.mem a now s1 → LinkReady s1 := fun due =>
    due.preserves lm.mem ready (fun r => fail_due_arp_ready ready r)
  cases (resolve4_effect lm.mem _ _ _ _).mp run with
  | group => exact ready
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact hdue due
  | full _ _ _ _ _ _ _ _ _ ask due => exact (ask_at_step_kept ask).ready (hdue due).unread
  | taken _ _ _ _ _ _ tail due =>
    have ready1 := hdue due
    cases tail with
    | noCredit => exact ready1.unread
    | write _ _ _ _ forget asMut write _ ask =>
      obtain rfl := Library.ok_inj ((forget_neighbour_hint_eq _ _ _).symm.trans forget)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((mem_nb_mut _).symm.trans asMut)
      exact (ask_at_step_kept ask).ready (ready1.table (row_written_places write _))

theorem request_header_ready {a b : lm.State}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} (ready : LinkReady a)
    (run : Link.request_header lm.mem a = ok (o, b)) : LinkReady b := by
  cases (request_header_effect lm.mem _ _ _).mp run with
  | early => exact ready
  | scanned _ fail scan =>
    rw [scan.frame]
    exact (fail_due_arp_ready ready fail).unread

theorem write_request_ready {a b : lm.State} {out out' : Slice U8} (ready : LinkReady a)
    (run : Link.write_request lm.mem a out = ok (b, out')) : LinkReady b := by
  obtain ⟨at_, count, _, _, none_, some_⟩ := write_request_effect lm.mem run
  by_cases same : at_ = count
  · rw [none_ same]; exact ready
  · have keep := (some_ same).keeps
    refine ready.table (write_request_places run) ?_
    simp only [readyParts, keep.nd, keep.owed_start, keep.owed_len, keep.owed_up_start, keep.owed_up_len,
      keep.upward_notices, tablePlaces]

private theorem answer_ready {a b : lm.State} {d : fictionet_proto_link.arp.Decoded}
    {neighbour : Std.Array U8 6#usize} {sender target : U32} (ready : LinkReady a)
    (answer : ArpAnswer lm.mem a d neighbour sender target b) : LinkReady b := by
  cases answer with
  | request _ owe => exact (owe_step_kept owe).ready ready
  | other => exact ready

theorem arp_ready {a b : lm.State} {now : U64} {p : Slice U8} (ready : LinkReady a)
    (run : Link.arp lm.mem a now p = ok b) : LinkReady b := by
  cases (arp_effect lm.mem _ _ _ _).mp run with
  | undecoded | refused | unaddressed | badSender | groupSender | groupTarget => exact ready
  | elsewhere _ _ _ _ _ _ merge _ => exact merge_ready ready merge
  | toUs _ _ _ _ _ _ merge _ add answer =>
    have merged := merge_ready ready merge
    cases add with
    | merged => exact answer_ready merged answer
    | added learn => exact answer_ready (merge_ready merged learn) answer

/-- Every step leaves a ready link ready. -/
theorem linkReadyKeeper : Keeper (lm := lm) LinkReady where
  advance _ ready := ready.unread
  unch ready _ step := step.ready ready
  dfs := destination_for_send_ready
  resolve4 ready _ run := resolve4_ready ready run
  requestHeader := request_header_ready
  writeRequest := write_request_ready
  failDueArp ready _ run := fail_due_arp_ready ready run
  arp _ := arp_ready
  notice _ fewer ready := { ready with
    owed_up_len := fewer.trans ready.owed_up_len, enough_places := ready.enough_places.same rfl }

namespace LinkReady

/-- A new Link holds no address, owes nothing, and has streams to draw from. -/
theorem of_new {config : memory.Config} {arenas : lm.Arenas} {medium : Medium} {address : Std.Array U8 6#usize}
    {sources : Sources} {deviceMtu : U32} {link : lm.State}
    (ran : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some link)) : LinkReady link := by
  cases link_new_to_run lm.mem config arenas medium address sources deviceMtu _ ran with
  | created _ _ _ _ _ _ ndCall _ _ _ _ fields =>
    obtain ⟨w, run⟩ := nd_new_to_run lm.mem _ _ _ _ _ _ _ _ ndCall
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
      owed_up_start := by
        rw [fields.owedUpStartEq]
        exact (new_places ran).room.notice
      owed_up_len := by rw [fields.owedUpLenEq]; exact Nat.zero_le _
      enough_places := (new_places ran).room
      random := by rw [fields.ndEq, run.randomEq]; exact drawn.ok
      nonces := by rw [fields.ndEq, run.noncesEq]; exact nonces
      retrans := by rw [fields.ndEq, run.retransEq]; simp [nd.RETRANS_TIMER_MS] }

theorem set_ipv4_broadcasts {a b : lm.State} {addresses : Slice U32} (ready : LinkReady a)
    (ran : Link.set_ipv4_broadcasts lm.mem a addresses = ok b) : LinkReady b := by
  have frame := LinkLayerTop.set_ipv4_broadcasts_frame ran
  exact ready.table (tablePlaces_eq.mpr
    ⟨LinkLayerTop.set_ipv4_broadcasts_places ran, by rw [frame], by rw [frame]⟩) (by rw [frame]; rfl)

end LinkReady

end LinkLayerReady
