import LinkLayer.Effect.HeaderFrame
import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Top.WantRetry

/-! Pure native Link-layer clock preservation leaves (`link.now ≤ bound` and
`link.now = old`) for egress operations (`advance`, `send_to`, `header`,
`resolving_v6`, `prepare`, `emit`, `wrap_resolved`, `wrap`, `want`,
`want_retry`). Independent of Link history and `StateInv`. -/

open Aeneas Aeneas.Std Result fictionet_core
open LinkEffect LinkLayerState LinkLayerArp LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- `call_time now` never exceeds `now`. -/
theorem call_time_val_le {now t : U64}
    (h : fictionet_core.layer.call_time now = ok t) : t.val ≤ now.val := by
  rw [Machines.call_time_eq] at h
  cases Library.ok_inj h
  rw [Machines.callNow_val]
  exact Nat.min_le_left _ _

/-- `Link.advance` never moves `link.now` past `max link.now now`. -/
theorem link_advance_clock_le {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU} {now : U64} {bound : Nat}
    (h : fictionet_layer_link.Link.advance mem s now = ok s')
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  rw [LinkEffect.advance_eq] at h
  cases Library.ok_inj h
  change (LinkEffect.advancedNow s.now now).val ≤ bound
  rw [LinkEffect.advancedNow_val]
  omega

/-- `Link.send_to` leaves `link.now` unchanged. -/
theorem link_send_to_keeps_now {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32} {ans : fictionet_layer_link.SendTo}
    (h : fictionet_layer_link.Link.send_to mem s rq = ok (ans, s')) :
    s'.now = s.now := by
  obtain ⟨_, header⟩ := LinkEffect.header_of_send_to mem _ _ _ _ h
  rw [LinkEffect.header_frame mem header]

/-- `Link.header` leaves `link.now` unchanged. -/
theorem link_header_keeps_now {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32}
    {ans : layer.Sending fictionet_interface_frames.Device
      fictionet_interface_datagrams.SendRefusal}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      mem s rq = ok (ans, s')) : s'.now = s.now := by
  rw [LinkEffect.header_frame mem h]

/-- `Link.resolving_v6` leaves `link.now` unchanged. -/
theorem link_resolving_v6_keeps_now {s s' : ArrayLink}
    {rq : fictionet_interface_packets.Frame U32} {hop : Option U128}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
      Mem s rq = ok (hop, s')) : s'.now = s.now := by
  obtain ⟨ans, hread, _⟩ := LinkEffect.resolving_v6_read s rq
  cases (Library.ok_pair_inj (hread.symm.trans h)).2; rfl

private theorem write_nd_ready_keeps_now {s s' : ArrayLink} {now : U64}
    {out out' : Slice U8} {b : Bool}
    (h : fictionet_layer_link.discovery.Link.write_nd_ready Mem s now out = ok (b, s', out')) :
    s'.now = s.now := by
  cases LinkEffect.write_nd_ready_steps h with
  | dad run =>
    obtain ⟨_, _, _, _, _, _, _, frame⟩ := LinkLayerNdWire.emit_dad_own_update run
    rw [← frame]
  | ns run =>
    obtain ⟨_, _, _, _, _, kept⟩ := LinkEffect.emit_ns_row run
    exact kept.now
  | rs run => exact (LinkEffect.emit_rs_keeps_parts run).now
  | none => rfl

private theorem sending6_keeps_now {s s' : ArrayLink} {now : U64} {addr dst : U128}
    (h : fictionet_layer_link.discovery.Link.sending6 Mem s now addr dst = ok s') :
    s'.now = s.now := by
  obtain ⟨s1, dest, steps⟩ := LinkEffect.sending6_steps h
  have first : s1.now = s.now := by cases dest <;> rfl
  cases steps with
  | unheld => exact first
  | @held _ _ _ s2 _ _ _ timer _ use =>
    have second : s2.now = s1.now := by
      cases timer with
      | passed => rfl
      | reachable _ _ run =>
        rcases LinkEffect.neighbour_timer_applies run with rfl | ⟨_, _, applied⟩
        · rfl
        · exact (LinkLayerTop.apply6_now_rs applied).1
    cases use with
    | passed => exact second.trans first
    | stale _ _ run => exact (LinkLayerTop.apply6_now_rs run).1.trans (second.trans first)

private theorem send_clock_bound {now : U64} {bound : Nat} (hn : now.val ≤ bound) :
    SendKeeper now (fun s => s.now.val ≤ bound) where
  advance hs := link_advance_clock_le (LinkEffect.advance_eq Mem _ now) hs hn
  dfs hs run := by
    rw [clock_of_clockParts (destination_for_send_clockParts run)]
    exact hs
  step _ hs step := by
    cases step with
    | resolve4 run => rwa [clock_of_clockParts (resolve4_clockParts run)]
    | requestHeader run => rwa [clock_of_clockParts (request_header_clockParts run)]
    | writeRequest run => rwa [clock_of_clockParts (write_request_clockParts run)]
    | failDueArp _ run => rwa [clock_of_clockParts (fail_due_arp_clockParts run)]
    | quiet step =>
      cases step with
      | due => exact hs
      | timers run => rwa [(timers_now_solicit run).1]
      | prune run => rwa [(prune_owed_now_solicit run).1]
      | sending6 run => rwa [sending6_keeps_now run]
      | resolve6 run => rwa [(resolve6_now_solicit run).1]
      | writeNd run => rwa [write_nd_ready_keeps_now run]
      | popOwed run => rwa [(pop_owed_now_rs run).1]
      | dadRefused run =>
        obtain ⟨_, _, _, _, kept⟩ := LinkEffect.dad_refused_row run
        rwa [kept.now]

/-- `Link.prepare` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_prepare_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {o : Option (layer.Header fictionet_interface_frames.Device)}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (o, s'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  exact prepare_preserves (send_clock_bound hn) hs h

/-- `Link.emit` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_emit_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat} {out out' : Slice U8}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Mem s now out = ok (s', out'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  exact emit_preserves (send_clock_bound hn) hs h

/-- `Link.wrap_resolved` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_wrap_resolved_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {rq : fictionet_interface_packets.Frame U32} {to_ : Std.Array U8 6#usize}
    {out out' : Slice U8}
    (h : fictionet_layer_link.Link.wrap_resolved Mem s now rq to_ out = ok (s', out'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  exact wrap_resolved_preserves (send_clock_bound hn) hs h

/-- `Link.wrap` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_wrap_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {rq : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Mem s now rq out = ok (s', out'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  exact wrap_preserves (send_clock_bound hn) hs h

/-- `Link.want` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_want_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {rq : fictionet_interface_packets.Frame U32}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Mem s now rq = ok s')
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  exact want_preserves (send_clock_bound hn) hs h

/-- `Link.want_retry` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_want_retry_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {rq : fictionet_interface_packets.Frame U32} {o : Option layer.Retry}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
      Mem s now rq = ok (o, s'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  exact link_want_clock_le (LinkLayerTop.want_of_want_retry Mem h) hs hn

#print axioms call_time_val_le
#print axioms link_advance_clock_le
#print axioms link_send_to_keeps_now
#print axioms link_header_keeps_now
#print axioms link_resolving_v6_keeps_now
#print axioms link_prepare_clock_le
#print axioms link_emit_clock_le
#print axioms link_wrap_resolved_clock_le
#print axioms link_wrap_clock_le
#print axioms link_want_clock_le
#print axioms link_want_retry_clock_le

end StackGlue.Poll
