import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Deferred.Settle
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6

/-! # Neighbor Discovery core proofs for a host's link

This file: `dropped_forces_missed`, `assigned_source_iff_assigned`, `has_tentative_iff`, `schedule_due_val`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- If `dropped` is non-empty under `StateInv`, any `missedAt` at `t ≥ s.now` yields `m = true`. -/
theorem dropped_forces_missed {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} {dropped live : List _root_.Link.Calls.Solicited}
    (hdis : q.nd.ipv6Disabled = false)
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, (q.nd.assigned x.target = true ∧
        (q.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
      (q.nd.missedDeadline = true ∨
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none))
    {t : Nat} (ht : s.now.val ≤ t) {m : Bool} (hm : _root_.Link.Calls.missedAt c q.nd t m)
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped) :
    m = true := by
  apply hm.mpr
  rcases hdrop x hx with ⟨⟨-, h1⟩, hmd | ⟨h2, h3, hnd⟩⟩
  · exact Or.inl hmd
  · right
    refine ⟨hdis, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, h1, h2, by unfold _root_.Link.Nd.Host.maxAnycastDelayTime; omega,
      fun ⟨b, hb, _⟩ => by rw [hnd _ (by omega)] at hb; cases hb⟩)))⟩
    exact hperm.mem_iff.mpr (List.mem_append_left live hx)

theorem assigned_source_iff_assigned {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ a, nd.Nd.assigned_source lm.mem s.nd = ok a ∧
      (a ≠ 0#u128 → q.nd.assignedUnicast (ip6Of a) = true) ∧
      (a = 0#u128 ↔ ¬ ∃ x, q.nd.assignedUnicast x = true) := by
  obtain ⟨a, ha, hne, hz⟩ := assigned_source_spec s.nd inv.own_len_le
    (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
  refine ⟨a, ha, ?_, ?_⟩
  · intro h
    obtain ⟨o, ho, hasg, huni, rfl⟩ := hne h
    unfold _root_.Link.Calls.NdState.assignedUnicast
    rw [inv.own_eq, List.any_eq_true]
    exact ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩,
      List.mem_filterMap.mpr ⟨o, ho, by simp [hasg]⟩, by simp [huni]⟩
  · constructor
    · rintro rfl ⟨x, hx⟩
      unfold _root_.Link.Calls.NdState.assignedUnicast at hx
      rw [inv.own_eq, List.any_eq_true] at hx
      obtain ⟨oa, hoa, hcond⟩ := hx
      obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoa
      cases hs : o.state with
      | Tentative => simp [hs] at hfm; subst hfm; simp at hcond
      | Assigned =>
        simp [hs] at hfm; subst hfm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact hz rfl o ho ⟨hs, hcond.1.2⟩
      | Duplicate => simp [hs] at hfm
    · intro hno
      by_contra hne0
      obtain ⟨o, ho, hasg, huni, rfl⟩ := hne hne0
      apply hno
      refine ⟨ip6Of o.address, ?_⟩
      unfold _root_.Link.Calls.NdState.assignedUnicast
      rw [inv.own_eq, List.any_eq_true]
      exact ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩,
        List.mem_filterMap.mpr ⟨o, ho, by simp [hasg]⟩, by simp [huni]⟩

theorem has_tentative_iff {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ b, nd.Nd.has_tentative lm.mem s.nd = ok b ∧
      (b = true ↔ ∃ oa ∈ q.nd.own, ∃ d, oa.status = .tentative d) := by
  obtain ⟨b, hb, hbf⟩ := has_tentative_spec s.nd inv.own_len_le
  refine ⟨b, hb, hbf.trans ?_⟩
  rw [inv.own_eq]
  constructor
  · rintro ⟨o, ho, ht⟩
    exact ⟨⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩,
      List.mem_filterMap.mpr ⟨o, ho, by simp [ht]⟩, ⟨o.dad.sent.val, 0⟩, rfl⟩
  · rintro ⟨oa, hoa, d, hd⟩
    obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoa
    cases hs : o.state with
    | Tentative => exact ⟨o, ho, hs⟩
    | Assigned => simp [hs] at hfm; subst hfm; simp at hd
    | Duplicate => simp [hs] at hfm

theorem schedule_due_val (s : lm.State) (at' : U64) :
    (if at' < s.due then at' else s.due).val = min at'.val s.due.val := by
  split <;> rename_i h
  · have : at'.val < s.due.val := by scalar_tac
    omega
  · have : ¬ (at'.val < s.due.val) := fun hc => h (by scalar_tac)
    omega

/-- Confirmation can preserve or retire a terminal credit in the Neighbor Cache. -/
theorem confirm6_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {confirm : fictionet_interface_packets.Confirm}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : discovery.Link.confirm6 lm.mem s s.now confirm = ok s') : ResolutionCapacity s' := by
  obtain ⟨next, _, _, confirm6_spec_with_capacity_post⟩ := confirm6_spec_with_capacity inv confirm
  have native := confirm6_spec_with_capacity_post.run
  have preserves := confirm6_spec_with_capacity_post.capacity
  rw [run, ok.injEq] at native
  rw [native]
  exact preserves cap

/-- An IPv6 address command preserves every pending resolution's terminal credit. -/
theorem request_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {rq : fictionet_interface_packets.AddressRequest}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : discovery.Link.request lm.mem s s.now rq = ok s') : ResolutionCapacity s' := by
  obtain ⟨next, _, _, _, request_spec_with_capacity_post⟩ := request_spec_with_capacity inv rq
  have native := request_spec_with_capacity_post.run
  have preserves := request_spec_with_capacity_post.capacity
  rw [run, ok.injEq] at native
  rw [native]
  exact preserves cap

private theorem take_remove_mem_take_succ {α : Type} (l : List α) (j k : Nat) (x : α)
    (hx : x ∈ (l.take j ++ l.drop (j + 1)).take k) :
    x ∈ l.take (k + 1) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_take]
  have hi_k : i < k := by rw [List.length_take] at hi; omega
  have hi_app : i < (l.take j ++ l.drop (j + 1)).length := by rw [List.length_take] at hi; omega
  by_cases hij : i < (l.take j).length
  · rw [List.getElem_append_left hij, List.getElem_take]
    have hi_l : i < l.length := by rw [List.length_take] at hij; omega
    have hget : (l.take (k + 1))[i]'(by rw [List.length_take]; omega) = l[i]'hi_l := List.getElem_take
    exact hget ▸ List.getElem_mem (by rw [List.length_take]; omega)
  · rw [List.getElem_append_right (Nat.not_lt.mp hij), List.getElem_drop]
    have hi_drop : i - (l.take j).length < (l.drop (j + 1)).length := by
      rw [List.length_append] at hi_app; omega
    have hjl : j + 1 ≤ l.length := by
      rw [List.length_drop] at hi_drop; omega
    have hlt_j : (l.take j).length = j := by rw [List.length_take]; omega
    have hidx_lt : j + 1 + (i - (l.take j).length) < k + 1 := by rw [hlt_j]; omega
    have hidx_l : j + 1 + (i - (l.take j).length) < l.length := by
      rw [List.length_drop] at hi_drop; rw [hlt_j]; omega
    exact List.mem_take_iff_getElem.mpr ⟨j + 1 + (i - (l.take j).length), Nat.lt_min.mpr ⟨hidx_lt, hidx_l⟩, rfl⟩

/-- The actual quiet prepared state contains no selectable outbound frame. -/
theorem prepare_none_owed_len_before_due {c : _root_.Link.Calls.Config}
    {s next : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (early : max (min now.val (U64.max - 1)) s.now.val < s.due.val)
    (arpEarly : max (min now.val (U64.max - 1)) s.now.val < s.arp_due.val)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem s now = ok (none, next))
    (und : LinkLayerDeferred.Undeferred s (max s.now.val (min now.val (U64.max - 1)))) :
    next.owed_len = 0#usize := by
  rcases (prepare_before_due_frame_spec inv now early arpEarly none run).2 rfl with h | ⟨_, _, _, settle, hdef⟩
  · exact h
  · rw [LinkLayerDeferred.settle_not_deferred inv settle und] at hdef
    cases hdef

/-- A real before-deadline selection and its completed emission keep an
initially empty upward queue empty. This says nothing about device supply. -/
theorem prepare_emit_owed_up_empty_before_due {c : _root_.Link.Calls.Config}
    {s prepared next : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now : U64)
    (early : max (min now.val (U64.max - 1)) s.now.val < s.due.val)
    (arpEarly : max (min now.val (U64.max - 1)) s.now.val < s.arp_due.val) (empty : s.owed_up_len = 0#usize)
    (header : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (out written : Slice U8)
    (ready : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      lm.mem s now = ok (some header, prepared))
    (emitted : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      lm.mem prepared now out = ok (next, written)) :
    prepared.owed_up_len = 0#usize ∧ next.owed_up_len = 0#usize := by
  have hp := prepare_owed_up_eq_before_due inv now early arpEarly (some header) ready
  have he := LinkLayerState.emit_owed_up_eq prepared next now out written emitted
  exact ⟨hp.trans empty, he.trans (hp.trans empty)⟩

end LinkLayerNdCore
