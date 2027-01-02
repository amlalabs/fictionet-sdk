import LinkLayer.Top.Deps.NoMore
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.PlanUnsent

/-! # A frame planned is one less to go

`emit` of the frame planned takes it off the measures of the work at one time (`plan_emit_drops`), and `unsent` drops it
or puts off the address test it is for (`plan_unsent_drops`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerWakeProgress LinkEffect LinkDriven

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s s' : lm.State} {q : _root_.Link.Calls.State}
  {now : U64} {out out' : Slice U8} {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}

private theorem nd_drops (inv : StateInv c s q) (due : s.now ≥ s.due)
    (write : discovery.Link.write_nd_ready lm.mem s s.now out = ok (true, s', out')) :
    linkBurst s' < linkBurst s ∧ (¬ TestGoes s → EmitDrop s s') := by
  obtain ⟨at_, tested⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
  obtain ⟨place, _, asked⟩ := LinkLayerNdWire.ready_ns_spec s s.now inv.own_len_le
  obtain ⟨_, solicits, goes⟩ := LinkLayerNdWire.ready_rs_spec s s.now
  unfold discovery.Link.write_nd_ready at write
  rw [tested.run, Std.bind_ok] at write
  split at write
  · next inside =>
    obtain ⟨⟨_, _⟩, sent, rest⟩ := Library.bind_ok_inv write
    cases Library.ok_inj rest
    obtain ⟨_, there, state, unsent, -⟩ := tested.found inside
    exact ⟨emit_dad_burst_lt inv at_ out _ inside _ there state unsent sent, absurd ⟨due, at_, tested.run, inside⟩⟩
  rw [asked.run, Std.bind_ok, LinkLayerNdCore.cache_len_eq, Std.bind_ok] at write
  split at write
  · next inside =>
    obtain ⟨⟨_, _⟩, sent, rest⟩ := Library.bind_ok_inv write
    cases Library.ok_inj rest
    have inside : place.val < s.nd.cache.val.length := by simpa [UScalar.lt_equiv] using inside
    obtain ⟨-, _, there, ready⟩ := asked.found inside
    have dropped := emit_ns_drop inv place out _ inside _ there ready sent
    exact ⟨dropped.burst_lt, fun _ => dropped⟩
  rw [solicits, Std.bind_ok] at write
  split at write
  · next is =>
    obtain ⟨⟨_, _⟩, sent, rest⟩ := Library.bind_ok_inv write
    cases Library.ok_inj rest
    have dropped := emit_rs_drop out _ (goes.mp is) sent
    exact ⟨dropped.burst_lt, fun _ => dropped⟩
  · cases Library.ok_inj write

private theorem owed_drops (inv : StateInv c s q) (some_ : s.owed_len ≠ 0#usize) {item : Owed}
    (pop : Link.pop_owed lm.mem s 0#usize = ok (item, s')) : EmitDrop s s' := by
  have some_ : 0 < s.owed_len.val := Nat.pos_of_ne_zero fun none_ => some_ (UScalar.eq_of_val_eq none_)
  obtain ⟨_, _, popped⟩ := pop_owed_spec s 0#usize inv.owed_start_lt inv.owed_len_le some_
  cases Library.ok_inj (popped.run.symm.trans pop)
  have shorter := popped.owed_len_dec
  have nd : s'.nd = s.nd := congrArg (·.nd) popped.frame
  have rows : s'.neighbours = s.neighbours := congrArg (·.neighbours) popped.frame
  have known : knownNdCount s' ≤ knownNdCount s := by
    unfold knownNdCount
    rw [popped.ring]
    conv_rhs => rw [popped.split]
    simp only [List.countP_append, List.countP_cons]
    omega
  have core : coreWakeRank s' ≤ coreWakeRank s := by
    unfold coreWakeRank
    rw [nd]
    omega
  refine ⟨?_, ?_, fun _ => by unfold ownSum; rw [nd], congrArg (·.now) popped.frame⟩
  · unfold linkBurst dadUnsentCount rsBurst arpBurst
    rw [nd, rows]
    omega
  · unfold tightCore rsBurst arpBurst nsSum
    rw [nd, rows]
    omega

variable {R : lm.State → Prop}

/-- **`emit` takes the frame planned off the work.** Only the first solicitation of an address test counts elsewhere. -/
theorem plan_emit_drops (inv : StateInv c s q) (held : min now.val (U64.max - 1) ≤ s.now.val) (plan : PlanAt R s hd)
    (size : out.length = hd.len.val) (run : lm.layer.emit s now out = ok (s', out')) :
    linkBurst s' < linkBurst s ∧ (¬ TestGoes s → EmitDrop s s') := by
  have steps := emit_steps lm.mem run
  rw [advancedLink_at held] at steps
  cases steps with
  | nd due write => exact nd_drops inv due write
  | arp _ _ write =>
    have dropped := write_request_drop out out' write
    exact ⟨dropped.burst_lt, fun _ => dropped⟩
  | owed _ _ some_ pop =>
    have dropped := owed_drops inv some_ pop
    exact ⟨dropped.burst_lt, fun _ => dropped⟩
  | nothing nd arp none_ =>
    exfalso
    cases plan with
    | nd _ _ due ready some_ =>
      obtain ⟨_, _, _, _, went⟩ := LinkLayerNdWire.write_nd_ready_spec inv out _ ready some_ size
      cases Library.ok_inj (went.run.symm.trans (nd due))
    | arp _ _ _ goes =>
      obtain ⟨-, _, _, _, _, went⟩ := arp_writes inv goes size
      cases Library.ok_inj (went.run.symm.trans (arp (Nat.not_lt.mp goes.due)))
    | owed _ _ _ _ some_ => exact some_ none_

/-- **`unsent` of the frame planned** puts off the address test it is for, or drops the frame, planned once more. -/
theorem plan_unsent_drops (inv : StateInv c s q) (timed : SolicitAtInv s) (cap : ResolutionCapacity s)
    (held : min now.val (U64.max - 1) ≤ s.now.val) (plan : PlanAt AlmostRest s hd)
    {f : fictionet_interface_datagrams.SendRefusal} (run : lm.layer.unsent s now f = ok s') :
    (∃ at_, discovery.Link.ready_dad lm.mem s s.now = ok at_ ∧ at_ < s.nd.own_len ∧
      discovery.Link.dad_refused lm.mem s s.now at_ = ok s') ∨
    ∃ ready, NoMore s ready ∧ ready.now = s.now ∧ EmitDrop ready s' := by
  have steps := unsent_effect.mp run
  rw [advancedLink_at held] at steps
  cases steps with
  | tested _ ready inside refused => exact .inl ⟨_, ready, inside, refused⟩
  | dropped none_ dropped =>
    obtain ⟨z, prepared, again, -⟩ := plan_again inv cap (solicit_due_of_inv timed) plan (Nat.min_le_left s.now.val _)
    have test : ¬ TestGoes z := fun ⟨due, _, ready, inside⟩ => by
      obtain ⟨_, first, outside⟩ := none_ (again.due due)
      rw [again.tests, again.clock] at ready
      obtain rfl := Library.ok_inj (ready.symm.trans first)
      exact outside (again.own_len ▸ inside)
    refine .inr ⟨z, (prepare_no_more inv prepared).1, again.clock, ?_⟩
    obtain ⟨_, size, is⟩ := drop_unsent_writes (lm := lm) (plan_short again.inv again.plan)
    rw [is prepared] at dropped
    obtain ⟨⟨_, _⟩, emitted, rest⟩ := Library.bind_ok_inv dropped
    cases Library.ok_inj rest
    exact (plan_emit_drops again.inv (by rw [again.clock]; exact Nat.min_le_left _ _) again.plan size emitted).2 test

end LinkLayerTop
