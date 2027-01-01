import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Lemmas.Reassemble.ReasmFind
import IpLayer.Lemmas.Arrive.Answers
import CoreProofs.Lemmas.Loop.Admissible

/-! # What expiry and opening a slot leave in the reassembly memory

`free`, `end_slot`, `expire`, `expire_key` and `slot_for` write block marks at most: every slot's headers and data
stay where they are, the freed slot's too. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r1 r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- `r'` has the sizes of `r`, and in its memory the headers and data of every slot are those of `r`. -/
structure DataKept (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  count : r'.count = r.count
  data_max : r'.data_max = r.data_max
  holding : r'.holding = r.holding
  octets : ∀ bs, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
    ∃ bs', mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' ∧ bs'.length = bs.length ∧
      ∀ j p, slotBase r.data_max.val j ≤ p → p < slotBlocksOff r.data_max.val j → bs'.val[p]? = bs.val[p]?

theorem DataKept.refl (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : DataKept mem r r :=
  ⟨rfl, rfl, rfl, fun bs read => ⟨bs, read, rfl, fun _ _ _ _ => rfl⟩⟩

theorem DataKept.trans (first : DataKept mem r r1) (second : DataKept mem r1 r') : DataKept mem r r' where
  count := second.count.trans first.count
  data_max := second.data_max.trans first.data_max
  holding := second.holding.trans first.holding
  octets := fun bs read => by
    obtain ⟨bs1, read1, len1, same1⟩ := first.octets bs read
    obtain ⟨bs2, read2, len2, same2⟩ := second.octets bs1 read1
    refine ⟨bs2, read2, len2.trans len1, fun j p low high => ?_⟩
    rw [first.data_max] at same2
    exact (same2 j p low high).trans (same1 j p low high)

/-- The octets of slot `j` before its marks end before the next slot starts. -/
theorem slotBlocksOff_le (dataMax j : Nat) : slotBlocksOff dataMax j ≤ slotBase dataMax (j + 1) := by
  unfold slotBlocksOff slotBase slotBytesNat
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem FreeWfPost.dataKept {i : Usize} (read : ∃ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (post : FreeWfPost mem r i r') : DataKept mem r r' where
  count := post.count_eq
  data_max := post.data_max_eq
  holding := post.holding_eq
  octets := fun bs memory => by
    obtain ⟨ss, slots⟩ := read
    obtain ⟨ss', bs', after⟩ := post.wf.memSlices
    obtain ⟨_, _, len, _, others⟩ := post.slices_after ss bs ss' bs' slots memory after.slots_ref after.memory_ref
    refine ⟨bs', after.memory_ref, len, fun j p low high => ?_⟩
    by_cases same : j = i.val
    · subst same; exact post.before_marks bs bs' memory after.memory_ref p high
    · exact others j same p low (Nat.lt_of_lt_of_le high (slotBlocksOff_le _ _))

/-- Freeing a slot that is not the one held. -/
theorem reasm_free_kept {i : Usize} (wf : ReasmWf mem r) (inside : i.val < r.count.val) (free_ : r.holding.val ≠ i.val)
    (ran : reasm.Reassembly.free mem r i = ok r') : ReasmWf mem r' ∧ DataKept mem r r' := by
  obtain ⟨ss, bs, slices⟩ := wf.memSlices
  obtain ⟨r2, post⟩ := reasm_free_wf_spec mem r i wf.laws wf.dataMaxBound wf.dataMaxAligned wf.holdingBound inside
    free_ ⟨ss, bs, slices.slots_ref, slices.memory_ref, slices.count_le, slices.memory_fit, slices.slot_wf,
      fun j lt _ => slices.held_iff j lt, slices.keys_distinct, slices.turns_valid⟩
  cases Library.ok_inj (ran.symm.trans post.ok_eq)
  exact ⟨post.wf, post.dataKept ⟨ss, slices.slots_ref⟩⟩

/-- A slot whose time is up is not the one held. -/
theorem reasm_expired_not_held {i : Usize} {now : U64} (wf : ReasmWf mem r) (inside : i.val < r.count.val)
    (up : reasm.Reassembly.expired mem r i now = ok true) : r.holding.val ≠ i.val := by
  obtain ⟨ss, bs, slices⟩ := wf.memSlices
  intro same
  have held := (slices.held_iff i.val inside).mpr same.symm
  obtain ⟨_, b, run, iff_⟩ := reasm_expired_wf_spec mem r i now wf inside ss slices.slots_ref
  have active := (iff_.mp (Library.ok_inj (run.symm.trans up))).1
  rw [held] at active; cases active

theorem end_slot_kept {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize} {now : U64}
    (wf : ReasmWf mem ip.reasm) (inside : i.val < ip.reasm.count.val) (free_ : ip.reasm.holding.val ≠ i.val)
    (ran : Ip.end_slot mem ip i now = ok ip') : ReasmWf mem ip'.reasm ∧ DataKept mem ip.reasm ip'.reasm := by
  unfold Ip.end_slot at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact reasm_free_kept wf inside free_ free

/-- The reassembly part of what `expire_loop` returns. -/
private def loopReasm {A C : Type} (out : A × Re × Sl × Usize × Usize × Usize × U64 × C) :
    reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  ⟨out.2.1, out.2.2.1, out.2.2.2.1, out.2.2.2.2.1, out.2.2.2.2.2.1, out.2.2.2.2.2.2.1⟩

private theorem expire_loop_kept {now : U64} : ∀ (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) i out,
    Ip.expire_loop mem ip now i = ok out → ReasmWf mem ip.reasm →
      ReasmWf mem (loopReasm out) ∧ DataKept mem ip.reasm (loopReasm out) := by
  apply Ip.expire_loop.fixpoint_induct mem now
    (motive := fun f => ∀ ip i out, f ip i = ok out → ReasmWf mem ip.reasm →
      ReasmWf mem (loopReasm out) ∧ DataKept mem ip.reasm (loopReasm out))
  · exact Loop.answers_admissible2 _
  · intro f ih ip i out ran wf
    dsimp only at ran
    split at ran
    · rename_i inside
      obtain ⟨up, checked, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨next, ended, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      have first : ReasmWf mem next.reasm ∧ DataKept mem ip.reasm next.reasm := by
        split at ended
        · rename_i yes; subst yes
          exact end_slot_kept wf inside (reasm_expired_not_held wf inside checked) ended
        · cases Library.ok_inj ended; exact ⟨wf, .refl _⟩
      have rest := ih _ _ _ ran first.1
      exact ⟨rest.1, first.2.trans rest.2⟩
    · cases Library.ok_inj ran; exact ⟨wf, .refl _⟩

theorem expire_kept {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (wf : ReasmWf mem ip.reasm)
    (ran : Ip.expire mem ip now = ok ip') : ReasmWf mem ip'.reasm ∧ DataKept mem ip.reasm ip'.reasm := by
  unfold Ip.expire at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, loop, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact expire_loop_kept _ _ _ loop wf

theorem expire_key_kept {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {key : reasm.Key} {now : U64}
    (wf : ReasmWf mem ip.reasm) (ran : Ip.expire_key mem ip key now = ok ip') :
    ReasmWf mem ip'.reasm ∧ DataKept mem ip.reasm ip'.reasm := by
  unfold Ip.expire_key at ran
  obtain ⟨i, found, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · exact expire_kept wf ran
  · rename_i some_
    obtain ⟨up, checked, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · rename_i yes; subst yes
      have inside : i.val < ip.reasm.count.val := by
        obtain ⟨ss, bs, slices⟩ := wf.memSlices
        obtain ⟨j, post⟩ := reasm_find_wf_spec mem ip.reasm key wf ss slices.slots_ref
        cases Library.ok_inj (found.symm.trans post.ok_eq)
        exact Nat.lt_of_le_of_ne post.le_count fun same => some_ (UScalar.eq_of_val_eq same)
      exact end_slot_kept wf inside (reasm_expired_not_held wf inside checked) ran
    · cases Library.ok_inj ran; exact ⟨wf, .refl _⟩

private theorem open_kept {key : reasm.Key} {now timeout : U64} {i : Usize}
    (ran : reasm.Reassembly.open mem r key now timeout = ok (i, r')) :
    DataKept mem r r' := by
  have h : r'.memory = r.memory ∧ r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding := by
    unfold reasm.Reassembly.open at ran
    simp only [lift, Std.bind_ok] at ran
    split at ran
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨free, _, ran⟩ := Library.bind_ok_inv ran
      split at ran
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨mid, hpl, ran⟩ := Library.bind_ok_inv ran
        have hpl_fields : mid.memory = r.memory ∧ mid.count = r.count ∧
            mid.data_max = r.data_max ∧ mid.holding = r.holding := by
          unfold reasm.Reassembly.put_last at hpl
          obtain ⟨_, _, hpl⟩ := Library.bind_ok_inv hpl
          obtain ⟨_, _, hpl⟩ := Library.bind_ok_inv hpl
          obtain ⟨⟨_, _⟩, _, hpl⟩ := Library.bind_ok_inv hpl
          simp only [Std.uncurry_apply_pair] at hpl
          obtain ⟨_, _, hpl⟩ := Library.bind_ok_inv hpl
          cases Library.ok_inj hpl
          exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        split at ran <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact hpl_fields)
  obtain ⟨hm, hc, hd, hh⟩ := h
  exact ⟨hc, hd, hh, fun bs read => ⟨bs, by rw [hm]; exact read, rfl, fun _ _ _ _ => rfl⟩⟩

private theorem open_oldest_kept {key : reasm.Key} {now timeout : U64} {i : Usize}
    (wf : ReasmWf mem r) (ran : reasm.Reassembly.open_oldest mem r key now timeout = ok (i, r')) :
    DataKept mem r r' := by
  unfold reasm.Reassembly.open_oldest at ran
  split at ran
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl _
  · obtain ⟨old, hold, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl _
    · rename_i hne
      obtain ⟨mid, hfree, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨ss, bs, hsl⟩ := wf.memSlices
      obtain ⟨out, hout, hle, _, hsome⟩ := reasm_oldest_spec mem r wf ss hsl.slots_ref
      cases Library.ok_inj (hold.symm.trans hout)
      have hlt : old.val < r.count.val :=
        Nat.lt_of_le_of_ne hle fun heq => hne (UScalar.eq_of_val_eq heq)
      obtain ⟨hol, hact, _⟩ := hsome hlt
      have hnot_held : r.holding.val ≠ old.val := by
        intro heq
        have hh := (hsl.held_iff old.val hlt).mpr heq.symm
        rw [hh] at hact; cases hact
      obtain ⟨_, hkept1⟩ := reasm_free_kept wf hlt hnot_held hfree
      exact hkept1.trans (open_kept ran)

/-- `slot_for` writes block marks at most: every slot's headers and data stay where they are. -/
theorem slot_for_kept {key : reasm.Key} {now timeout : U64} {i : Usize}
    (wf : ReasmWf mem r) (ran : v4.slot_for mem r key now timeout = ok (i, r')) :
    DataKept mem r r' := by
  unfold v4.slot_for at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact .refl _)
  · obtain ⟨⟨j, mid⟩, hopen, ran2⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran2
    split at ran2
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran2
      exact open_kept hopen
    · rename_i hge
      have hmid : mid = r := by
        obtain ⟨ss, bs, hsl⟩ := wf.memSlices
        have hopen' := hopen
        unfold reasm.Reassembly.open at hopen'
        simp only [lift, Std.bind_ok] at hopen'
        split at hopen'
        · exact (Library.ok_pair_inj hopen').2.symm
        · obtain ⟨free, hff, hopen'⟩ := Library.bind_ok_inv hopen'
          split at hopen'
          · exact (Library.ok_pair_inj hopen').2.symm
          · rename_i hne
            have hfl := IpLayerMoves.reasm_first_free_lt hff hne
            obtain ⟨mid0, hpl, hopen'⟩ := Library.bind_ok_inv hopen'
            obtain ⟨⟨_, _⟩, _, hopen'⟩ := Library.bind_ok_inv hopen'
            simp only [Std.uncurry_apply_pair] at hopen'
            obtain ⟨⟨_, _⟩, _, hopen'⟩ := Library.bind_ok_inv hopen'
            simp only [Std.uncurry_apply_pair] at hopen'
            obtain ⟨_, _, hopen'⟩ := Library.bind_ok_inv hopen'
            have hcnt : mid.count = r.count := (open_kept hopen).count
            split at hopen' <;>
            · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hopen'
              exfalso; apply hge; show free.val < mid.count.val; rw [hcnt]; exact hfl
      subst hmid
      exact open_oldest_kept wf ran2

end IpLayerReassemble
