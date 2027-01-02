import LinkLayer.Lemmas.Nd.Wire.NoneReady
import LinkLayer.Lemmas.ShortFrame
import LinkLayer.Step.Driven.Plan.Prepared
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Top.Deps.OwedEmits

/-! # The frame planned goes

`emit` at the clock of a plan (`PlanAt`) writes the frame planned, as events of the reading (`plan_emits`). Only a
solicitation of an address test is one that `unsent` answers for itself. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect LinkDriven

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
  {now : U64} {out : Slice U8}

/-- The solicitation of an address test goes at the link's clock. -/
def TestGoes (s : lm.State) : Prop :=
  s.now ≥ s.due ∧ ∃ at_, discovery.Link.ready_dad lm.mem s s.now = ok at_ ∧ at_ < s.nd.own_len

/-- The frame of Neighbor Discovery that is ready goes. -/
private theorem nd_emits (inv : StateInv c s q) (timed : SolicitAtInv s) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (due : s.now ≥ s.due) {len : Usize} (ready : discovery.Link.nd_ready_len lm.mem s s.now = ok len)
    (some_ : len > 0#usize) (size : out.length = len.val) :
    ∃ s' out' es q', EmitRun c s now q out s' out' es q' ∧ (¬ TestGoes s → FramesNotDad c es) := by
  obtain ⟨s', out', e, q', went⟩ := LinkLayerNdWire.write_nd_ready_spec inv out len ready some_ size
  refine ⟨s', out', [e], q',
    { run := emit_of_steps lm.mem (by rw [advancedLink_at held]; exact .nd due went.run)
      out_len := went.out_len.trans size.symm
      runs := runs_single went.step
      below_nil := by simp [went.below_out]
      above_nil := by simp [went.above_out]
      up_nil := by simp [went.up_out]
      down_eq := by simp [went.down_out]
      time_ok := by simp [went.time]
      plain := by simpa using went.plain
      inv := went.inv
      solicit_at := write_nd_ready_preserves_solicitAtInv went.run timed
      clean := emit_frame_step_preserves_cleanAt went.step went.below_out went.above_out went.up_out went.down_out went.time
        went.inv }, fun none_ e' member _ t a opts ip icmp r w is => ?_⟩
  cases List.mem_singleton.mp member
  subst is
  have clock := went.time
  simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, Option.some.injEq] at clock
  subst clock
  exact none_ ⟨due, dad_ready_of_step inv went.step⟩

theorem ndIdle_of_quiet (inv : StateInv c s q) (quiet : NdQuiet s) : NdIdle lm.mem s out := fun due => by
  obtain ⟨_, ready, none_⟩ := quiet due
  exact LinkLayerNdWire.write_nd_ready_none inv.own_len_le ready none_ out

theorem arpIdle_of_quiet (quiet : ArpQuiet s) : ArpIdle lm.mem s out := fun due => by
  cases quiet with
  | early ahead => exact absurd ahead (Nat.not_lt.mpr due)
  | idle _ _ wanted len =>
    unfold Link.write_request
    rw [wanted, Std.bind_ok, len, Std.bind_ok, ite_eq_left rfl]

/-- The ARP request wanted is written. -/
theorem arp_writes (inv : StateInv c s q) {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} (goes : ArpGoes s hd)
    (size : out.length = hd.len.val) :
    out.val.length = 60 ∧ ∃ s' out' es q', WriteRequestPreservesNdPost c s q out s' out' es q' := by
  obtain ⟨index, _, wanted, count, other⟩ := goes.wanted
  obtain rfl := Library.ok_inj ((neighbours_len_eq s).symm.trans count)
  obtain ⟨_, found⟩ := wanted_spec s s.now
  obtain rfl := Library.ok_inj (found.run.symm.trans wanted)
  have within := lt_of_le_of_ne found.idx_le fun same => other (UScalar.eq_of_val_eq (by simpa using same))
  have sixty : out.val.length = 60 := size.trans (by rw [goes.header, min_frame_eq]; rfl)
  exact ⟨sixty, write_request_preserves_nd inv _ wanted within out sixty⟩

/-- The ARP request wanted goes. -/
private theorem arp_emits (inv : StateInv c s q) (timed : SolicitAtInv s) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (nd : NdQuiet s) {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} (goes : ArpGoes s hd)
    (size : out.length = hd.len.val) :
    ∃ s' out' es q', EmitRun c s now q out s' out' es q' ∧ FramesNotDad c es := by
  obtain ⟨sixty, s', out', es, q', went⟩ := arp_writes inv goes size
  exact ⟨s', out', es, q',
    { run := emit_of_steps lm.mem (by
        rw [advancedLink_at held]; exact .arp (ndIdle_of_quiet inv nd) (Nat.not_lt.mp goes.due) went.run)
      out_len := went.out_len.trans sixty.symm
      runs := went.runs
      below_nil := went.below_out
      above_nil := went.above_out
      up_nil := went.up_out
      down_eq := went.down_frame
      time_ok := went.time_ok
      plain := plainFrame_of_short went.runs went.below_out (by simp [went.down_frame, went.out_len])
      inv := went.inv
      solicit_at := solicitAtInv_of_rsFields (congrArg rsFields went.nd_eq) timed
      clean := went.clean }, went.no_dad_frames⟩

variable {R : lm.State → Prop} {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}

/-- **The frame planned goes.** -/
theorem plan_emits (inv : StateInv c s q) (timed : SolicitAtInv s) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (plan : PlanAt AlmostRest s hd) (size : out.length = hd.len.val) :
    ∃ s' out' es q', EmitRun c s now q out s' out' es q' ∧ (¬ TestGoes s → FramesNotDad c es) := by
  cases plan with
  | nd _ _ due ready some_ => exact nd_emits inv timed held due ready some_ size
  | arp _ _ nd goes =>
    obtain ⟨_, _, _, _, went, other⟩ := arp_emits inv timed held nd goes size
    exact ⟨_, _, _, _, went, fun _ => other⟩
  | owed rest _ nd arp some_ whole read measured =>
    obtain ⟨_, _, _, _, went, other⟩ := owed_emits inv timed held rest.fresh (ndIdle_of_quiet inv nd)
      (arpIdle_of_quiet arp) some_ (owed_head inv some_ whole read) measured size
    exact ⟨_, _, _, _, went, fun _ => other⟩

/-- A frame planned is at most 96 octets long. -/
theorem plan_short (inv : StateInv c s q) (plan : PlanAt R s hd) : hd.len.val ≤ 96 := by
  cases plan with
  | nd _ _ _ ready _ =>
    obtain ⟨_, _, _, _, _, read⟩ := LinkLayerNdWire.nd_ready_len_spec s s.now inv.own_len_le
    obtain rfl := Library.ok_inj (ready.symm.trans read.len_run)
    exact read.len_le.trans (by decide)
  | arp _ _ _ goes => rw [goes.header, min_frame_eq]; decide
  | owed _ _ _ _ some_ whole read measured => exact owed_short inv (owed_head inv some_ whole read) measured

end LinkLayerTop
