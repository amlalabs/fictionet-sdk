import LinkLayer.Effect.Prepare
import LinkLayer.Effect.Header
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.WriteRequest
import LinkLayer.Effect.AskAt
import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.NdReady

/-! Pure native Link-layer clock preservation leaves (`link.now ≤ bound` and
`link.now = old`) for egress operations (`advance`, `send_to`, `header`,
`resolving_v6`, `prepare`, `emit`, `wrap_resolved`, `wrap`, `want`,
`want_retry`). Independent of Link history and `StateInv`. -/

open Aeneas Aeneas.Std Result fictionet_core
open LinkEffect LinkLayerState LinkLayerArp LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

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

private theorem prepare_header_keeps_now {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32}
    {ans : layer.Sending (Std.Array U8 6#usize) fictionet_interface_datagrams.SendRefusal}
    (h : fictionet_layer_link.Link.prepare_header mem s rq = ok (ans, s')) :
    s'.now = s.now := by
  rcases LinkEffect.prepare_header_frame mem s s' rq ans h with rfl | ⟨_, hrun⟩
  · rfl
  · rw [hrun.frame]

/-- `Link.send_to` leaves `link.now` unchanged. -/
theorem link_send_to_keeps_now {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32} {ans : fictionet_layer_link.SendTo}
    (h : fictionet_layer_link.Link.send_to mem s rq = ok (ans, s')) :
    s'.now = s.now := by
  unfold fictionet_layer_link.Link.send_to at h
  obtain ⟨⟨dec, s1⟩, hprep, hrest⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at hrest
  cases dec <;> (cases (Library.ok_pair_inj hrest).2; exact prepare_header_keeps_now hprep)

/-- `Link.header` leaves `link.now` unchanged. -/
theorem link_header_keeps_now {M A N O N6 R6 D6 Ow OU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU}
    {s s' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU}
    {rq : fictionet_interface_packets.Frame U32}
    {ans : layer.Sending fictionet_interface_frames.Device
      fictionet_interface_datagrams.SendRefusal}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      mem s rq = ok (ans, s')) : s'.now = s.now := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at h
  obtain ⟨⟨dec, s1⟩, hprep, hrest⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at hrest
  cases dec <;> (cases (Library.ok_pair_inj hrest).2; exact prepare_header_keeps_now hprep)

/-- `Link.resolving_v6` leaves `link.now` unchanged. -/
theorem link_resolving_v6_keeps_now {s s' : ArrayLink}
    {rq : fictionet_interface_packets.Frame U32} {o : Option U64}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6
      Mem s rq = ok (o, s')) : s'.now = s.now := by
  obtain ⟨ans, hread, _⟩ := LinkEffect.resolving_v6_read s rq
  cases (Library.ok_pair_inj (hread.symm.trans h)).2; rfl

/-- `Link.prepare` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_prepare_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {o : Option (layer.Header fictionet_interface_frames.Device)}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (o, s'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  have hsettle : ∀ {s1 s2 s3 : ArrayLink}, LinkEffect.PrepareSettle Mem s now s1 s2 s3 →
      s3.now.val ≤ bound := by
    intro s1 s2 s3 st
    have h1 := link_advance_clock_le st.advance hs hn
    have h2 : s2.now = s1.now := by
      cases st.timers with
      | due _ run => exact (timers_now_solicit run).1
      | early _ => rfl
    have h3 : s3.now = s2.now := by
      cases st.prune with
      | owed _ run => exact (prune_owed_now_solicit run).1
      | empty _ => rfl
    rw [h3, h2]; exact h1
  cases (LinkEffect.prepare_effect Mem s now o s').mp h with
  | owed st | nd st => exact hsettle st
  | held st _ held =>
    have h3 := hsettle st
    cases held <;> exact h3
  | due st _ _ _ _ _ _ tail =>
    have h3 := hsettle st
    cases tail with
    | quiet _ => exact h3
    | request _ hdr => rw [request_header_now_eq hdr]; exact h3
  | idle st _ _ _ tail =>
    have h3 := hsettle st
    cases tail with
    | quiet _ => exact h3
    | request _ hdr => rw [request_header_now_eq hdr]; exact h3

private theorem write_nd_ready_keeps_now {s s' : ArrayLink} {now : U64}
    {out out' : Slice U8} {b : Bool}
    (h : fictionet_layer_link.discovery.Link.write_nd_ready Mem s now out = ok (b, s', out')) :
    s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.write_nd_ready at h
  pop h; split at h
  · obtain ⟨⟨s1, _⟩, hed, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    obtain ⟨_, _, _, _, _, _, _, frame⟩ := LinkLayerNdWire.emit_dad_own_update hed
    rw [← frame]
  · pop h; pop h; split at h
    · obtain ⟨⟨s1, _⟩, hen, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      unfold fictionet_layer_link.discovery.Link.emit_ns at hen
      pop hen; pop hen; pop hen; pop hen; pop hen; pop2 hen; pop hen
      pop2 hen; pop2 hen; pop2 hen; pop hen; pop hen
      cases (Library.ok_pair_inj hen).1; rfl
    · pop h; split at h
      · obtain ⟨⟨s1, _⟩, her, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        unfold fictionet_layer_link.discovery.Link.emit_rs at her
        pop her; pop her; pop her; pop her; pop2 her; pop her; pop her; pop2 her; pop her
        cases (Library.ok_pair_inj her).1; rfl
      · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl

/-- `Link.emit` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_emit_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat} {out out' : Slice U8}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Mem s now out = ok (s', out'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
  have h1 := link_advance_clock_le hadv hs hn
  split at h
  · obtain ⟨⟨b, s2, _⟩, hnd, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h2 : s2.now = s1.now := write_nd_ready_keeps_now hnd
    split at h
    · cases (Library.ok_pair_inj h).1; rw [h2]; exact h1
    · obtain ⟨at', count, _, _, hsame, hrow⟩ := LinkEffect.write_request_effect Mem h
      by_cases heq : at' = count
      · rw [hsame heq, h2]; exact h1
      · have hk := (hrow heq).keeps; rw [hk.now, h2]; exact h1
  · obtain ⟨⟨owed, s2⟩, hpop, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h2 : s2.now = s1.now := (pop_owed_now_rs hpop).1
    cases owed with
    | Arp _ => pop h; cases (Library.ok_pair_inj h).1; rw [h2]; exact h1
    | Nd _ => pop h; pop2 h; pop h; cases (Library.ok_pair_inj h).1; rw [h2]; exact h1

private theorem neighbour_timer_keeps_now {s s' : ArrayLink} {now : U64}
    {n : fictionet_layer_link.nd.Neighbour6}
    (h : fictionet_layer_link.discovery.Link.neighbour_timer Mem s now n = ok s') :
    s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.neighbour_timer at h
  split at h
  · exact (apply6_now_rs h).1
  · cases hr : n.entry.reach <;> rw [hr] at h
    · pop h; split at h
      · pop2 h; exact (apply6_now_rs h).1
      · cases Library.ok_inj h; rfl
    · pop h; split at h
      · pop2 h; exact (apply6_now_rs h).1
      · cases Library.ok_inj h; rfl
    · cases Library.ok_inj h; rfl
    · pop h; split at h
      · pop2 h; exact (apply6_now_rs h).1
      · cases Library.ok_inj h; rfl
    · pop h; split at h
      · pop2 h; exact (apply6_now_rs h).1
      · cases Library.ok_inj h; rfl

private theorem sending6_keeps_now {s s' : ArrayLink} {now : U64} {addr dst : U128}
    (h : fictionet_layer_link.discovery.Link.sending6 Mem s now addr dst = ok s') :
    s'.now = s.now := by
  unfold fictionet_layer_link.discovery.Link.sending6 at h
  pop h; split at h
  · cases Library.ok_inj h; rfl
  · pop h; pop h
    obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have h1 : s1.now = s.now := by
      split at hs1
      · pop hs1; cases Library.ok_inj hs1; rfl
      · cases Library.ok_inj hs1; rfl
    pop h; pop h; split at h
    · cases Library.ok_inj h; exact h1
    · pop h; pop h; pop2 h; pop2 h
      obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
      have h2 : s2.now = s1.now := by
        split at hs2
        · exact neighbour_timer_keeps_now hs2
        · cases Library.ok_inj hs2; rfl
      pop h; pop h; pop2 h; split at h
      · pop2 h; exact (apply6_now_rs h).1.trans (h2.trans h1)
      · cases Library.ok_inj h; exact h2.trans h1

/-- `Link.wrap_resolved` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_wrap_resolved_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {rq : fictionet_interface_packets.Frame U32} {to_ : Std.Array U8 6#usize}
    {out out' : Slice U8}
    (h : fictionet_layer_link.Link.wrap_resolved Mem s now rq to_ out = ok (s', out'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  unfold fictionet_layer_link.Link.wrap_resolved at h
  cases hm : s.medium with
  | Ip =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at h
    cases (Library.ok_pair_inj h).1; exact hs
  | Ethernet =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    cases hop : rq.next_hop with
    | V4 _ =>
      rw [hop] at h; pop h; pop h; cases (Library.ok_pair_inj h).1; exact hs
    | V6 _ =>
      rw [hop] at h
      obtain ⟨n1, hct, h⟩ := Library.bind_ok_inv h
      pop h
      obtain ⟨s1, hwrap, h⟩ := Library.bind_ok_inv h
      pop h; pop h; cases (Library.ok_pair_inj h).1
      unfold fictionet_layer_link.Link.wrapping6 at hwrap
      obtain ⟨s0, hadv, hwrap⟩ := Library.bind_ok_inv hwrap
      pop hwrap
      have h0 := link_advance_clock_le hadv hs ((call_time_val_le hct).trans hn)
      rw [sending6_keeps_now hwrap]; exact h0

/-- `Link.wrap` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_wrap_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {rq : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      Mem s now rq out = ok (s', out'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  pop2 h; split at h
  · cases (Library.ok_pair_inj h).1; exact hs
  · obtain ⟨⟨o, s1⟩, hdfs, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h1 : s1.now = s.now := by
      cases (LinkEffect.destination_for_send_effect Mem _ rq.next_hop (o, s1)).mp hdfs with
      | kept _ _ => rfl
      | remembered _ _ hrem => rw [((remember_neighbour_effect Mem _ s1 _).1 hrem).frame]
    cases o with
    | none => cases (Library.ok_pair_inj h).1; rw [h1]; exact hs
    | some _ => exact link_wrap_resolved_clock_le h (by rw [h1]; exact hs) hn

private theorem resolve4_keeps_now {s s' : ArrayLink} {now : U64} {addr : U32}
    (h : fictionet_layer_link.Link.resolve4 Mem s now addr = ok s') : s'.now = s.now := by
  cases (LinkEffect.resolve4_effect Mem s now addr s').mp h with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => rfl
  | full _ _ _ _ _ _ _ _ _ ask => exact (LinkEffect.ask_at_keeps_parts Mem ask).now
  | taken _ _ _ _ _ _ tail =>
    cases tail with
    | noCredit _ _ _ _ => rfl
    | write _ _ _ _ forget _ _ _ ask =>
      have h1 := (LinkEffect.ask_at_keeps_parts Mem ask).now
      unfold fictionet_layer_link.Link.forget_neighbour_hint at forget
      split at forget <;> (cases Library.ok_inj forget; exact h1)

/-- `Link.want` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_want_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {rq : fictionet_interface_packets.Frame U32}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      Mem s now rq = ok s')
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  pop2 h; split at h
  · cases Library.ok_inj h; exact hs
  · obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    have h1 := link_advance_clock_le hadv hs hn
    cases hnh : rq.next_hop with
    | V4 _ => rw [hnh] at h; pop h; rw [resolve4_keeps_now h]; exact h1
    | V6 _ => rw [hnh] at h; pop h; rw [(resolve6_now_solicit h).1]; exact h1

/-- `Link.want_retry` preserves `link.now ≤ bound` whenever `now ≤ bound`. -/
theorem link_want_retry_clock_le {s s' : ArrayLink} {now : U64} {bound : Nat}
    {rq : fictionet_interface_packets.Frame U32} {o : Option layer.Retry}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
      Mem s now rq = ok (o, s'))
    (hs : s.now.val ≤ bound) (hn : now.val ≤ bound) : s'.now.val ≤ bound := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at h
  obtain ⟨s1, hwant, h⟩ := Library.bind_ok_inv h
  pop h
  split at h
  · split at h <;> (cases (Library.ok_pair_inj h).2; exact link_want_clock_le hwant hs hn)
  · cases (Library.ok_pair_inj h).2; exact link_want_clock_le hwant hs hn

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
