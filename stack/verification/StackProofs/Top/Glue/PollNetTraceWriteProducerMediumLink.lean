import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Top.Glue.PollUdpPublicEgressRetryMedium
import LinkLayer.Effect.Entry
import LinkLayer.Effect.WrapResolved
import LinkLayer.Effect.WriteRequest
import LinkLayer.Effect.Discovery.Resolving

/-! # Link's sends keep its medium

Every call of Link that the egress loop makes leaves `medium` as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp LinkEffect

open private advance_keeps_medium prune_owed_keeps_medium pop_owed_keeps_medium neighbour_timer_keeps_medium
  apply6_keeps_medium from StackProofs.Top.Glue.PollReceiveLoopMedium

set_option autoImplicit false

namespace StackGlue.Poll

private theorem sending6_keeps_medium {s s' : ArrayLink} {now : U64} {address destination : U128}
    (h : discovery.Link.sending6 Mem s now address destination = ok s') :
    s'.medium = s.medium := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : s1.medium = s.medium := by
      split at hs1
      · obtain ⟨_, -, hs1⟩ := bind_ok_elim hs1
        rw [ok.injEq] at hs1; rw [← hs1]
      · rw [ok.injEq] at hs1; rw [← hs1]
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact h1
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
      have h2 : s2.medium = s1.medium := by
        split at hs2
        · exact neighbour_timer_keeps_medium hs2
        · rw [ok.injEq] at hs2; rw [← hs2]
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact (apply6_keeps_medium h).trans (h2.trans h1)
      · rw [ok.injEq] at h; rw [← h]; exact h2.trans h1

private theorem emit_rs_keeps_medium {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (h : discovery.Link.emit_rs Mem s now out = ok (s', out')) : s'.medium = s.medium := by
  unfold discovery.Link.emit_rs at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]

private theorem emit_ns_keeps_medium {s s' : ArrayLink} {now : U64} {place : Usize}
    {out out' : Slice U8}
    (h : discovery.Link.emit_ns Mem s now place out = ok (s', out')) : s'.medium = s.medium := by
  unfold discovery.Link.emit_ns at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, h⟩ := bind_triple_ok_elim h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]

private theorem emit_dad_keeps_medium {s s' : ArrayLink} {now : U64} {at_ : Usize}
    {out out' : Slice U8}
    (h : discovery.Link.emit_dad Mem s now at_ out = ok (s', out')) : s'.medium = s.medium := by
  obtain ⟨_, _, _, rest⟩ := LinkLayerNdWire.emit_dad_own_update h
  obtain ⟨_, _, _, rest⟩ := rest
  obtain ⟨_, frame⟩ := rest
  rw [← frame]

private theorem write_nd_ready_keeps_medium {s s' : ArrayLink} {now : U64} {out out' : Slice U8} {b : Bool}
    (h : discovery.Link.write_nd_ready Mem s now out = ok (b, s', out')) :
    s'.medium = s.medium := by
  unfold discovery.Link.write_nd_ready at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
    exact emit_dad_keeps_medium hs1
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
      exact emit_ns_keeps_medium hs1
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]
        exact emit_rs_keeps_medium hs1
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; rw [← h.2.1]

theorem link_advance_keeps_medium {s s' : ArrayLink} {now : U64} (h : Link.advance Mem s now = ok s') :
    s'.medium = s.medium := advance_keeps_medium h

theorem link_wrap_resolved_keeps_medium {s s' : ArrayLink} {now : U64} {request : fictionet_interface_packets.Frame U32}
    {mac : Std.Array U8 6#usize} {out out' : Slice U8}
    (h : Link.wrap_resolved Mem s now request mac out = ok (s', out')) : s'.medium = s.medium := by
  cases LinkEffect.wrap_resolved_to_run Mem h with
  | bare _ => rfl
  | v4 _ _ _ _ => rfl
  | v6 _ _ wrapped _ _ =>
    unfold Link.wrapping6 at wrapped
    obtain ⟨_, moved, wrapped⟩ := bind_ok_elim wrapped
    obtain ⟨_, -, wrapped⟩ := bind_ok_elim wrapped
    exact (sending6_keeps_medium wrapped).trans (advance_keeps_medium moved)

private theorem remembered_keeps_medium {a b : ArrayLink} {slot : Usize}
    (run : RememberNeighbourRun Mem a slot b) : b.medium = a.medium := by
  rw [run.frame]

private theorem remember_keeps_medium {a b : ArrayLink} {slot : Usize}
    (run : Link.remember_neighbour Mem a slot = ok b) : b.medium = a.medium :=
  remembered_keeps_medium ((remember_neighbour_effect Mem _ _ _).mp run)

theorem link_wrap_keeps_medium {s s' : ArrayLink} {now : U64} {request : fictionet_interface_packets.Frame U32}
    {out out' : Slice U8}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now request out = ok (s', out')) :
    s'.medium = s.medium := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  obtain ⟨kept, _, read, h⟩ := bind_pair_ok_elim h
  have same : kept = s.medium := by
    cases kind : s.medium <;> rw [kind] at read <;> exact (Library.ok_pair_inj read).1.symm
  split at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact same
  · obtain ⟨o, s1, found, h⟩ := bind_pair_ok_elim h
    have first : s1.medium = s.medium := by
      cases (LinkEffect.destination_for_send_effect Mem _ _ _).mp found with
      | kept => exact same
      | remembered _ _ remember => exact (remember_keeps_medium remember).trans same
    cases o with
    | none => rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact first
    | some _ => exact (link_wrap_resolved_keeps_medium h).trans first

private theorem prepare_header_keeps_medium {a b : ArrayLink} {request : fictionet_interface_packets.Frame U32}
    {answer : _} (run : Link.prepare_header Mem a request = ok (answer, b)) : b.medium = a.medium := by
  rcases LinkEffect.prepare_header_frame Mem _ _ _ answer run with same | ⟨_, remember⟩
  · rw [same]
  · exact remembered_keeps_medium remember

theorem link_send_to_keeps_medium {a b : ArrayLink} {request : fictionet_interface_packets.Frame U32}
    {answer : SendTo} (run : Link.send_to Mem a request = ok (answer, b)) : b.medium = a.medium := by
  have again := run
  unfold Link.send_to at again
  obtain ⟨⟨planned, next⟩, prepared, _⟩ := Library.bind_ok_inv again
  cases (Library.ok_pair_inj ((LinkEffect.send_to_header Mem a request planned next prepared).1.symm.trans run)).2
  exact prepare_header_keeps_medium prepared

theorem link_header_keeps_medium {a b : ArrayLink} {request : fictionet_interface_packets.Frame U32} {answer : _}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem a request = ok (answer, b)) :
    b.medium = a.medium := by
  have again := run
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at again
  obtain ⟨⟨planned, next⟩, prepared, _⟩ := Library.bind_ok_inv again
  cases (Library.ok_pair_inj ((LinkEffect.send_to_header Mem a request planned next prepared).2.symm.trans run)).2
  exact prepare_header_keeps_medium prepared

theorem link_want_retry_keeps_medium {a b : ArrayLink} {now : U64} {request : fictionet_interface_packets.Frame U32}
    {answer : _}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem a now request = ok (answer, b)) :
    b.medium = a.medium := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at run
  obtain ⟨next, wanted, run⟩ := Library.bind_ok_inv run
  have kept := link_want_keeps_medium wanted
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · split at run <;> (cases (Library.ok_pair_inj run).2; exact kept)
  · cases (Library.ok_pair_inj run).2; exact kept

theorem link_resolving_keeps_medium {a b : ArrayLink} {request : fictionet_interface_packets.Frame U32} {answer : _}
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 Mem a request = ok (answer, b)) :
    b.medium = a.medium := by
  obtain ⟨_, read, _⟩ := LinkEffect.resolving_v6_read a request
  cases (Library.ok_pair_inj (read.symm.trans run)).2; rfl

private theorem fail_due_arp_keeps_medium {a b : ArrayLink} {now : U64} (run : Link.fail_due_arp Mem a now = ok b) :
    b.medium = a.medium :=
  LinkEffect.fail_due_arp_preserves (P := fun t => t.medium = a.medium)
    (fun old queued => (LinkEffect.queue_up_keeps_parts Mem queued).medium.trans old)
    (fun old _ _ _ => old) rfl run

private theorem request_header_keeps_medium {a b : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (run : Link.request_header Mem a = ok (o, b)) : b.medium = a.medium := by
  cases (LinkEffect.request_header_effect Mem _ _ _).mp run with
  | early => rfl
  | scanned _ fail scan =>
    have failed := fail_due_arp_keeps_medium fail
    rw [scan.frame]; exact failed

private theorem write_request_keeps_medium {a b : ArrayLink} {out out' : Slice U8}
    (run : Link.write_request Mem a out = ok (b, out')) : b.medium = a.medium := by
  obtain ⟨at_, count, _, _, none_, some_⟩ := write_request_effect Mem run
  by_cases same : at_ = count
  · rw [none_ same]
  · exact (some_ same).keeps.medium

theorem link_prepare_keeps_medium {s s' : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (o, s')) :
    s'.medium = s.medium := by
  have run := (LinkEffect.prepare_effect Mem s now o s').mp h
  have settled : ∀ {s1 s2 s3 : ArrayLink}, LinkEffect.PrepareSettle Mem s now s1 s2 s3 → s3.medium = s.medium := by
    intro s1 s2 s3 settle
    have first := advance_keeps_medium settle.advance
    have second : s2.medium = s.medium := by
      cases settle.timers with
      | due _ run => exact (timers_keeps_medium run).trans first
      | early _ => exact first
    cases settle.prune with
    | owed _ run => exact (prune_owed_keeps_medium run).trans second
    | empty _ => exact second
  have arp : ∀ {at_ : U64} {t s'' : ArrayLink}
      {hd : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)},
      LinkEffect.PrepareArp Mem at_ t hd s'' → s''.medium = t.medium := by
    intro at_ t s'' hd tail
    cases tail with
    | quiet _ => rfl
    | request _ r => exact request_header_keeps_medium r
  cases run with
  | owed settle => exact settled settle
  | nd settle => exact settled settle
  | held settle _ held =>
    have base := settled settle
    cases held <;> exact base
  | due settle _ _ _ _ _ _ tail =>
    have base := settled settle
    exact (arp tail).trans base
  | idle settle _ _ _ tail => exact (arp tail).trans (settled settle)

theorem link_emit_keeps_medium {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out = ok (s', out')) :
    s'.medium = s.medium := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have first := advance_keeps_medium hs1
  split at h
  · obtain ⟨b, s2, h⟩ := bind_triple_ok_elim h
    obtain ⟨_, hs2, h⟩ := h
    have second := (write_nd_ready_keeps_medium hs2).trans first
    split at h
    · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact second
    · exact (write_request_keeps_medium h).trans second
  · obtain ⟨owed, s2, hs2, h⟩ := bind_pair_ok_elim h
    have second := (pop_owed_keeps_medium hs2).trans first
    cases owed with
    | Arp _ =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact second
    | Nd _ =>
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact second

end StackGlue.Poll
