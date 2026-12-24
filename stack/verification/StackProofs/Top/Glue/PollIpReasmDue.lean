import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollIpPrepareIdleLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper

/-! # No reassembly is due yet, kept by every IP call that sends

`Ip.expire` and `Ip.prepare` end the reassemblies past their deadline. No other call of the
egress loop changes a reassembly, so none is due again at the same time. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize}

/-- The first deadline of a reassembly is after `tick`. -/
structure ReasmDueAfter (tick : U64) (ip : StackEffect.StackIp R MB) : Prop where
  slots : ReasmSlotsConsistent ip.reasm
  later : tick < ip.reasm.earliest

/-- After it none is due at its time. -/
theorem ip_expire_due_after {ip next : StackEffect.StackIp R MB} {now : U64} (slots : ReasmSlotsConsistent ip.reasm)
    (bound : now.val < U64.max - 1) (ran : Ip.expire (ipMem R MB) ip now = ok next) : ReasmDueAfter now next :=
  ⟨(ip_expire_slots slots ran).1, ip_expire_earliest_gt slots bound ran⟩

theorem ip_want_keeps_reasm {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (h : (ipTakes R MB).LayerInst.want s now rq = ok s') : s'.reasm = s.reasm := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (ipMem R MB) s now rq = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at h
  pop h; pop h; pop h
  split at h
  · pop h
    cases hsrc : rq.source with
    | V4 _ =>
      rw [hsrc] at h
      cases hdst : rq.destination with
      | V4 _ =>
        rw [hdst] at h; pop h; pop h; pop h
        obtain ⟨⟨_, _, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        split at h
        · cases Library.ok_inj h; rfl
        · pop h; split at h
          · pop h; cases Library.ok_inj h; rfl
          · cases Library.ok_inj h; rfl
      | V6 _ =>
        rw [hdst] at h; pop h
        split at h
        · pop h; cases Library.ok_inj h; rfl
        · cases Library.ok_inj h; rfl
    | V6 _ =>
      rw [hsrc] at h; pop h
      split at h
      · pop h; cases Library.ok_inj h; rfl
      · cases Library.ok_inj h; rfl
  · cases Library.ok_inj h; rfl

theorem ip_wrap_keeps_reasm {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.wrap s now rq out = ok (s', out')) : s'.reasm = s.reasm := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap (ipMem R MB) s now rq out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
  pop h; pop h; pop2 h
  cases hsrc : rq.source with
  | V4 _ =>
    rw [hsrc] at h
    cases hdst : rq.destination with
    | V6 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; rfl
    | V4 _ =>
      rw [hdst] at h; pop h; pop h; pop h
      obtain ⟨df, -, h⟩ := Library.bind_ok_inv h
      cases df with
      | Set => pop2 h; cases (Library.ok_pair_inj h).1; rfl
      | Clear =>
        pop h
        obtain ⟨⟨oid, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        cases oid with
        | none =>
          pop h; split at h
          · cases (Library.ok_pair_inj h).1; rfl
          · pop h; cases (Library.ok_pair_inj h).1; rfl
        | some _ => pop2 h; cases (Library.ok_pair_inj h).1; rfl
  | V6 _ =>
    rw [hsrc] at h
    cases hdst : rq.destination with
    | V4 _ => rw [hdst] at h; cases (Library.ok_pair_inj h).1; rfl
    | V6 _ =>
      rw [hdst] at h; pop h; pop2 h
      cases (Library.ok_pair_inj h).1; rfl

theorem ip_emit_keeps_reasm {s s' : StackEffect.StackIp R MB} {now : U64} {out out' : Slice U8}
    (h : (ipTakes R MB).LayerInst.emit s now out = ok (s', out')) : s'.reasm = s.reasm := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) s now out = ok (s', out') at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  pop2 h; pop2 h
  cases (Library.ok_pair_inj h).1; rfl

theorem ip_unsent_keeps_reasm {s s' : StackEffect.StackIp R MB} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (h : (ipTakes R MB).LayerInst.unsent s now why = ok s') : s'.reasm = s.reasm := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) s now why = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  pop h; cases Library.ok_inj h; rfl

theorem ip_unblocked_keeps_reasm {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.unblocked s = ok s') : s'.reasm = s.reasm := by
  dsimp only [ipTakes] at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at h
  cases Library.ok_inj h; rfl

theorem ip_lower_progress_keeps_reasm {s s' : StackEffect.StackIp R MB}
    (h : (ipTakes R MB).LayerInst.lower_progress s = ok s') : s'.reasm = s.reasm := by
  dsimp only [ipTakes] at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress at h
  pop2 h
  split at h
  · exact ip_unblocked_keeps_reasm h
  · cases Library.ok_inj h; rfl

theorem ip_deferred_for_keeps_reasm {s s' : StackEffect.StackIp R MB} {now : U64} {retry : layer.Retry}
    (h : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for (ipMem R MB) s now retry =
      ok s') : s'.reasm = s.reasm := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at h
  obtain ⟨mid, deferred, h⟩ := Library.bind_ok_inv h
  have same : mid.reasm = s.reasm := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at deferred
    pop deferred
    split at deferred <;> (cases Library.ok_inj deferred; rfl)
  obtain ⟨front, _, h⟩ := Library.bind_ok_inv h
  cases front <;> (cases Library.ok_inj h; exact same)

/-- What a preparation at `clock` does to the reassemblies: none was due, or it ends the overdue ones. -/
private theorem prepare_reasm {s s' : StackEffect.StackIp R MB} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (h : (ipTakes R MB).LayerInst.prepare s now = ok (o, s')) :
    ∃ clock : U64, (Machines.callNow now).val ≤ clock.val ∧
      (∀ bound : Nat, s.host.now.val ≤ bound → now.val ≤ bound → clock.val ≤ bound) ∧
      ((s'.reasm = s.reasm ∧ clock < s.reasm.earliest) ∨
        ∃ before after, before.reasm = s.reasm ∧ Ip.expire (ipMem R MB) before clock = ok after ∧ s'.reasm = after.reasm) := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) s now = ok (o, s') at h
  have within (bound : Nat) (start : s.host.now.val ≤ bound) (called : now.val ≤ bound) :
      s'.host.now.val ≤ bound := ip_prepare_clock_le h start called
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at h
  obtain ⟨now1, called, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj ((Machines.call_time_eq now).symm.trans called)
  pop h; pop h; pop h; pop h; pop h
  obtain ⟨host, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨mid, ended, h⟩ := Library.bind_ok_inv h
  have tail : s'.reasm = mid.reasm ∧ s'.host = mid.host := by
    have unblocked {a b : StackEffect.StackIp R MB} (ran : (ipTakes R MB).LayerInst.unblocked a = ok b) :
        b.reasm = a.reasm ∧ b.host = a.host := ⟨ip_unblocked_keeps_reasm ran, ip_unblocked_keeps_now ran⟩
    obtain ⟨front, -, h⟩ := Library.bind_ok_inv h
    cases front with
    | none => cases (Library.ok_pair_inj h).2; exact ⟨rfl, rfl⟩
    | some _ =>
      pop h
      cases waits : mid.retry with
      | none =>
        rw [waits] at h; dsimp only at h
        split at h <;> (cases (Library.ok_pair_inj h).2; exact ⟨rfl, rfl⟩)
      | some hop =>
        rw [waits] at h
        rcases hop with ⟨_, retry⟩
        dsimp only at h
        pop h
        split at h
        · cases retry with
          | At _ =>
            dsimp only at h
            split at h
            · obtain ⟨_, ran, h⟩ := Library.bind_ok_inv h
              cases (Library.ok_pair_inj h).2; exact unblocked ran
            · cases (Library.ok_pair_inj h).2; exact ⟨rfl, rfl⟩
          | OnLowerProgress => cases (Library.ok_pair_inj h).2; exact ⟨rfl, rfl⟩
        · obtain ⟨_, ran, h⟩ := Library.bind_ok_inv h
          cases (Library.ok_pair_inj h).2; exact unblocked ran
  have top := U64.max_eq
  have most : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have clamp := Machines.callNow_val
  split at ended
  · obtain ⟨eff, choice, ended⟩ := Library.bind_ok_inv ended
    obtain ⟨wake, waked, ended⟩ := Library.bind_ok_inv ended
    obtain rfl : s.reasm.earliest = wake := Library.ok_inj waked
    have chosen : (eff = Machines.callNow now ∨ eff = host.now) ∧ (Machines.callNow now).val ≤ eff.val := by
      split at choice
      · cases Library.ok_inj choice; exact ⟨.inl rfl, le_rfl⟩
      · rename_i less; cases Library.ok_inj choice; exact ⟨.inr rfl, Nat.le_of_not_lt less⟩
    have before : (Machines.callNow now).val ≤ (Machines.callNow eff).val := by
      have := clamp now; have := clamp eff; omega
    refine ⟨Machines.callNow eff, before, fun bound start called => ?_, ?_⟩
    · rcases chosen.1 with same | same
      · have := clamp now; have := clamp eff; rw [same] at this ⊢; omega
      · have kept : mid.host.now = host.now ∨ mid.host.now = Machines.callNow eff := by
          split at ended
          · rw [ip_expire_callNow] at ended
            exact (ip_expire_post (entries := host.pmtu6.to_slice) (by have := clamp eff; omega) ended).2.1
          · cases Library.ok_inj ended; exact .inl rfl
        have most := within bound start called
        rw [tail.2] at most
        have := clamp eff
        rcases kept with kept | kept <;> rw [kept] at most
        · rw [← same] at most; omega
        · exact most
    · split at ended
      · rw [ip_expire_callNow] at ended
        exact .inr ⟨{ s with host }, mid, rfl, ended, tail.1⟩
      · rename_i later
        cases Library.ok_inj ended
        refine .inl ⟨tail.1, ?_⟩
        change (Machines.callNow eff).val < s.reasm.earliest.val
        have : ¬ s.reasm.earliest.val ≤ eff.val := later
        have := clamp eff; omega
  · rename_i never
    cases Library.ok_inj ended
    refine ⟨Machines.callNow now, le_rfl, fun bound _ called => by have := clamp now; omega, .inl ⟨tail.1, ?_⟩⟩
    have never : s.reasm.earliest = core.num.U64.MAX :=
      Classical.byContradiction fun differs => never (bne_iff_ne.mpr differs)
    change (Machines.callNow now).val < s.reasm.earliest.val
    rw [never, most]; have := clamp now; omega

/-- After a preparation none is due at its time. -/
theorem ip_prepare_due_after {s s' : StackEffect.StackIp R MB} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))} (slots : ReasmSlotsConsistent s.reasm)
    (clock : s.host.now.val ≤ now.val) (bound : now.val < U64.max - 1)
    (h : (ipTakes R MB).LayerInst.prepare s now = ok (o, s')) : ReasmDueAfter now s' := by
  obtain ⟨at_, after, most, ran⟩ := prepare_reasm h
  rw [Machines.callNow_of_lt (by omega)] at after
  obtain rfl : at_ = now := UScalar.eq_of_val_eq (Nat.le_antisymm (most _ clock le_rfl) after)
  rcases ran with ⟨same, later⟩ | ⟨before, mid, start, ended, same⟩
  · exact ⟨same ▸ slots, same ▸ later⟩
  · have due := ip_expire_due_after (start ▸ slots) bound ended
    exact ⟨same ▸ due.slots, same ▸ due.later⟩

private theorem due_of_reasm {tick : U64} {a b : StackEffect.StackIp R MB} (same : b.reasm = a.reasm) :
    IpKept (ReasmDueAfter tick) a b := fun due => ⟨same ▸ due.slots, same ▸ due.later⟩

private theorem due_of_expire {tick now : U64} {a b : StackEffect.StackIp R MB}
    (ran : Ip.expire (ipMem R MB) a now = ok b) : IpKept (ReasmDueAfter tick) a b := fun due =>
  ⟨(ip_expire_slots due.slots ran).1, (ip_expire_slots due.slots ran).2 tick due.later⟩

/-- **No call that sends makes a reassembly due**, whatever clock it is given. -/
theorem reasmDueAfterKeeper (tick : U64) : IpSendKeeper (ReasmDueAfter (R := R) (MB := MB) tick) where
  lower_progress ran := due_of_reasm (ip_lower_progress_keeps_reasm ran)
  deferred_for ran := due_of_reasm (ip_deferred_for_keeps_reasm ran)
  emit ran := due_of_reasm (ip_emit_keeps_reasm ran)
  unsent ran := due_of_reasm (ip_unsent_keeps_reasm ran)
  prepare ran := by
    obtain ⟨_, _, _, ⟨same, _⟩ | ⟨_, _, start, ended, same⟩⟩ := prepare_reasm ran
    · exact due_of_reasm same
    · exact (due_of_reasm start).trans ((due_of_expire ended).trans (due_of_reasm same))
  path_mtu_clock _ := due_of_reasm rfl
  want ran := due_of_reasm (ip_want_keeps_reasm ran)
  wrap ran := due_of_reasm (ip_wrap_keeps_reasm ran)
  expire ran := due_of_expire ran

/-- The slots stay consistent too, before any of them has been ended. -/
theorem reasmSlotsKeeper : IpLowerKeeper (fun ip : StackEffect.StackIp R MB => ReasmSlotsConsistent ip.reasm) := by
  have still {a b : StackEffect.StackIp R MB} (same : b.reasm = a.reasm) :
      IpKept (fun ip => ReasmSlotsConsistent ip.reasm) a b := fun slots => by dsimp only; rw [same]; exact slots
  exact {
    lower_progress := fun ran => still (ip_lower_progress_keeps_reasm ran)
    deferred_for := fun ran => still (ip_deferred_for_keeps_reasm ran)
    emit := fun ran => still (ip_emit_keeps_reasm ran)
    unsent := fun ran => still (ip_unsent_keeps_reasm ran)
    prepare := fun ran => by
      obtain ⟨_, _, _, ⟨same, _⟩ | ⟨_, _, start, ended, same⟩⟩ := prepare_reasm ran
      · exact still same
      · exact (still start).trans (IpKept.trans (fun slots => (ip_expire_slots slots ended).1) (still same))
    path_mtu_clock := fun _ => still rfl }

#print axioms ip_expire_due_after
#print axioms ip_prepare_due_after
#print axioms reasmDueAfterKeeper
#print axioms reasmSlotsKeeper

end StackGlue.Poll
