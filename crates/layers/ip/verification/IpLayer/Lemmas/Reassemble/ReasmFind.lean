import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Lemmas.Runs
import IpLayer.Inv.Reasm.Builders
import CoreProofs.Lemmas.Loop.Admissible
import IpLayer.Lemmas.Arrive.SlotsMove

/-! # The reassembly slot of a key, and the first free one

This file: `reasm_find_wf_spec`, `reasm_find_spec`, `reasm_first_free_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-! ### `find` and `first_free` -/

/-- What `find_loop` from `k` returns: the first index `idx ≥ k` of an active slot with `key`, or `count`. -/
structure FindLoopPost (count : Usize) (key : reasm.Key) (slots : Slice reasm.Slot) (k idx : Usize) : Prop where
  ok_eq : reasm.Reassembly.find_loop count key slots k = ok idx
  start_le : k.val ≤ idx.val
  le_count : idx.val ≤ count.val
  /-- No active slot between `k` and `idx` has `key`. -/
  skipped : ∀ j, k.val ≤ j → j < idx.val →
      ∀ (hj : j < slots.val.length),
        (slots.val[j]'hj).phase.isActive = true → (slots.val[j]'hj).key ≠ key
  found : idx.val < count.val →
      ∃ (h : idx.val < slots.val.length),
        (slots.val[idx.val]'h).phase.isActive = true ∧
        (slots.val[idx.val]'h).key = key

private theorem find_loop_spec (count : Usize) (key : reasm.Key) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val ≤ n →
      ∃ idx, FindLoopPost count key slots k idx := by
  intro n
  induction n with
  | zero =>
    intro k hk_le hk
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    exact ⟨count,
      { ok_eq := by rw [reasm.Reassembly.find_loop]; simp only [hnotlt, ↓reduceIte]
        start_le := hk_le
        le_count := le_refl _
        skipped := fun j hj1 hj2 => by omega
        found := fun h => by omega }⟩
  | succ n ih =>
    intro k hk_le hk
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hksl' : k.val < slots.val.length := by simpa [Slice.length] using hksl
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      obtain ⟨b, hb, hbiff⟩ := same_key_spec sl.key key
      have hphase : (match sl.phase with
          | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false) =
          ok sl.phase.isActive := by cases sl.phase <;> rfl
      have hstep : (if k < count then do
            let slot ← Slice.index_usize slots k
            let used ← match slot.phase with
              | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false
            let b0 ← reasm.same_key slot.key key
            if used && b0 then ok k else do
              let at2 ← k + 1#usize
              reasm.Reassembly.find_loop count key slots at2
          else ok count) =
          (if sl.phase.isActive && b then ok k else do
            let at2 ← k + 1#usize
            reasm.Reassembly.find_loop count key slots at2) := by
        simp only [hlt, ↓reduceIte, hsl, bind_ok]
        rw [hphase, bind_ok, hb, bind_ok]
      by_cases hhit : (sl.phase.isActive && b) = true
      · obtain ⟨hact, hbe⟩ := Bool.and_eq_true _ _ |>.mp hhit
        refine ⟨k, { ok_eq := ?_, start_le := le_refl _, le_count := by omega,
                     skipped := fun j h1 h2 => by omega, found := fun _ => ?_ }⟩
        · rw [reasm.Reassembly.find_loop]; refine hstep.trans ?_; simp only [hhit, ↓reduceIte]
        · exact ⟨hksl', by rw [← hslv]; exact hact, by rw [← hslv]; exact hbiff.mp hbe⟩
      · have hhit_f : (sl.phase.isActive && b) = false := Bool.eq_false_iff.mpr hhit
        have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hloop⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        have h1 := hloop.start_le
        refine ⟨idx, { hloop with ok_eq := ?_, start_le := by omega, skipped := ?_ }⟩
        · rw [reasm.Reassembly.find_loop]
          refine hstep.trans ?_
          simp only [hhit_f, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok, hloop.ok_eq]
        · intro j hj1 hj2 hjl hact heqk
          by_cases hjk : j = k.val
          · subst hjk
            apply hhit
            rw [Bool.and_eq_true]
            exact ⟨by rw [hslv]; exact hact, hbiff.mpr (by rw [hslv]; exact heqk)⟩
          · exact hloop.skipped j (by rw [hk1v]; omega) hj2 hjl hact heqk
    · have hge : count.val ≤ k.val := by scalar_tac
      exact ⟨count,
        { ok_eq := by rw [reasm.Reassembly.find_loop]; simp only [hlt, ↓reduceIte]
          start_le := hk_le
          le_count := le_refl _
          skipped := fun j h1 h2 => by omega
          found := fun h => by omega }⟩

/-- What `reasm.Reassembly.find` returns over slots `ss`: the index of the active slot with `key`, or
`r.count` when there is none. -/
structure FindWfPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key)
    (ss : Slice reasm.Slot) (idx : Usize) : Prop where
  ok_eq : reasm.Reassembly.find mem r key = ok idx
  le_count : idx.val ≤ r.count.val
  found : idx.val < r.count.val →
      ∃ (h : idx.val < ss.val.length),
        (ss.val[idx.val]'h).phase.isActive = true ∧
        (ss.val[idx.val]'h).key = key
  missing : idx = r.count →
      ∀ (j : Nat), j < r.count.val → ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key

theorem reasm_find_wf_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key)
    (hwf : ReasmWf mem r) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ idx, FindWfPost mem r key ss idx := by
  intro ss hss
  obtain ⟨ss0, _, hsl0⟩ := hwf.memSlices
  have hss0 := hsl0.slots_ref
  have hcnt := hsl0.count_le
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  obtain ⟨idx, hloop_post⟩ :=
    find_loop_spec r.count key ss hcnt r.count.val 0#usize (Nat.zero_le _) (Nat.sub_le _ _)
  have hidx := hloop_post.ok_eq
  have hle := hloop_post.le_count
  have hprev := hloop_post.skipped
  have hfound := hloop_post.found
  refine ⟨idx, { ok_eq := ?_, le_count := hle, found := hfound, missing := ?_ }⟩
  · unfold reasm.Reassembly.find
    rw [hss, bind_ok, hidx]
  · intro heq j hj hjl hact
    exact hprev j (Nat.zero_le _) (by rw [heq]; exact hj) hjl hact

/-- Slot `idx` (in bounds by `h`) of `ss` is active, holds `key`, and matches the entry `(keyOf key, q)`. -/
structure FoundSlot (cfg : HostConfig) (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (key : reasm.Key)
    (ss : Slice reasm.Slot) (bs : Slice U8) (idx : Usize) (h : idx.val < ss.val.length)
    (q : FictionetSpec.Ip.Host.Reassembly) : Prop where
  active : (ss.val[idx.val]'h).phase.isActive = true
  key_eq : (ss.val[idx.val]'h).key = key
  mem : (keyOf key, q) ∈ qr
  slot_matches : SlotMatches cfg r.data_max.val bs idx.val (ss.val[idx.val]'h) (keyOf key) q

/-- A found slot whose reassembly has not given up is gathering. -/
theorem FoundSlot.gathering {cfg : HostConfig} {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)} {key : reasm.Key}
    {ss : Slice reasm.Slot} {bs : Slice U8} {idx : Usize} {h : idx.val < ss.val.length}
    {q : FictionetSpec.Ip.Host.Reassembly} (slot : FoundSlot cfg r qr key ss bs idx h q)
    (live : q.abandoned = false) : (ss.val[idx.val]'h).phase = .Gathering := by
  rcases slot.slot_matches.phaseMatch with ⟨gathering, _⟩ | ⟨_, abandoned⟩
  · exact gathering
  · rw [live] at abandoned; cases abandoned

/-- What `reasm.Reassembly.find` returns under `ReasmInv`: the index of the active slot with `key` and its
matching entry, or `r.count` when `qr` has no entry for `key`. -/
structure FindPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (key : reasm.Key)
    (ss : Slice reasm.Slot) (bs : Slice U8) (idx : Usize) : Prop where
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs
  ok_eq : reasm.Reassembly.find mem r key = ok idx
  le_count : idx.val ≤ r.count.val
  found : idx.val < r.count.val →
      ∃ (h : idx.val < ss.val.length) (q : FictionetSpec.Ip.Host.Reassembly), FoundSlot cfg r qr key ss bs idx h q
  missing : idx = r.count → ∀ q, (keyOf key, q) ∉ qr

theorem reasm_find_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8) (idx : Usize), FindPost mem cfg r qr key ss bs idx := by
  obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  obtain ⟨idx, hfind_post⟩ := reasm_find_wf_spec mem r key hinv.wf ss hss
  have hfind := hfind_post.ok_eq
  have hle := hfind_post.le_count
  have hfound := hfind_post.found
  have hmiss := hfind_post.missing
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  refine ⟨ss, bs, idx,
    { slots_ref := hss, memory_ref := hbs, ok_eq := hfind, le_count := hle, found := ?_, missing := ?_ }⟩
  · intro hlt
    obtain ⟨h, hact, hkeq⟩ := hfound hlt
    obtain ⟨q, hmem, hm⟩ := hact_qr idx.val hlt h hact
    rw [hkeq] at hmem hm
    exact ⟨h, q, { active := hact, key_eq := hkeq, mem := hmem, slot_matches := hm }⟩
  · intro heq q hmem
    obtain ⟨j, hslot⟩ := hqr_act (keyOf key) q hmem
    have hjcnt := hslot.lt_count
    have hjlen := hslot.lt_len
    have hact := hslot.active
    have hm := hslot.slot_matches
    have hkeq : (ss.val[j]'hjlen).key = key :=
      keyOf_inj hm.keyCanon hcanon hm.keyEq.symm
    exact hmiss heq j hjcnt hjlen hact hkeq

/-- What `first_free_loop` from `k` returns: the first index `idx ≥ k` of a `Free` slot, or `count`. -/
structure FirstFreeLoopPost (count : Usize) (slots : Slice reasm.Slot) (k idx : Usize) : Prop where
  ok_eq : reasm.Reassembly.first_free_loop count slots k = ok idx
  start_le : k.val ≤ idx.val
  le_count : idx.val ≤ count.val
  /-- No slot between `k` and `idx` is `Free`. -/
  skipped : ∀ j, k.val ≤ j → j < idx.val →
      ∀ (hj : j < slots.val.length), (slots.val[j]'hj).phase ≠ .Free
  found : idx.val < count.val →
      ∃ (h : idx.val < slots.val.length), (slots.val[idx.val]'h).phase = .Free

private theorem first_free_loop_spec (count : Usize) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val ≤ n →
      ∃ idx, FirstFreeLoopPost count slots k idx := by
  intro n
  induction n with
  | zero =>
    intro k hk_le hk
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    exact ⟨count,
      { ok_eq := by rw [reasm.Reassembly.first_free_loop]; simp only [hnotlt, ↓reduceIte]
        start_le := hk_le
        le_count := le_refl _
        skipped := fun j h1 h2 => by omega
        found := fun h => by omega }⟩
  | succ n ih =>
    intro k hk_le hk
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hksl' : k.val < slots.val.length := by simpa [Slice.length] using hksl
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      by_cases hph : sl.phase = .Free
      · exact ⟨k,
          { ok_eq := by
              rw [reasm.Reassembly.first_free_loop]
              simp only [hlt, ↓reduceIte, hsl, bind_ok, hph]
            start_le := le_refl _
            le_count := by omega
            skipped := fun j h1 h2 => by omega
            found := fun _ => ⟨hksl', by rw [← hslv, hph]⟩ }⟩
      · have hcount_max : count.val ≤ Usize.max := by scalar_tac
        obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
        obtain ⟨idx, hloop⟩ := ih k1 (by rw [hk1v]; omega) (by rw [hk1v]; omega)
        have h1 := hloop.start_le
        refine ⟨idx, { hloop with ok_eq := ?_, start_le := by omega, skipped := ?_ }⟩
        · rw [reasm.Reassembly.first_free_loop]
          simp only [hlt, ↓reduceIte, hsl, bind_ok]
          cases hph' : sl.phase with
          | Free => exact absurd hph' hph
          | _ => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hk1, hloop.ok_eq]
        · intro j hj1 hj2 hjl hfr
          by_cases hjk : j = k.val
          · subst hjk; rw [← hslv] at hfr; exact hph hfr
          · exact hloop.skipped j (by rw [hk1v]; omega) hj2 hjl hfr
    · have hge : count.val ≤ k.val := by scalar_tac
      exact ⟨count,
        { ok_eq := by rw [reasm.Reassembly.first_free_loop]; simp only [hlt, ↓reduceIte]
          start_le := hk_le
          le_count := le_refl _
          skipped := fun j h1 h2 => by omega
          found := fun h => by omega }⟩

/-- What `reasm.Reassembly.first_free` returns over slots `ss`: the index of a `Free` slot, or `r.count`
when every slot is in use. -/
structure FirstFreePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss : Slice reasm.Slot) (idx : Usize) : Prop where
  ok_eq : reasm.Reassembly.first_free mem r = ok idx
  le_count : idx.val ≤ r.count.val
  found : idx.val < r.count.val →
      ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase = .Free
  all_used : idx = r.count →
      ∀ (j : Nat), j < r.count.val → ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase ≠ .Free

theorem reasm_first_free_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hwf : ReasmWf mem r) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ idx, FirstFreePost mem r ss idx := by
  intro ss hss
  obtain ⟨ss0, _, hsl0⟩ := hwf.memSlices
  have hss0 := hsl0.slots_ref
  have hcnt := hsl0.count_le
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  obtain ⟨idx, hloop_post⟩ :=
    first_free_loop_spec r.count ss hcnt r.count.val 0#usize (Nat.zero_le _) (Nat.sub_le _ _)
  have hidx := hloop_post.ok_eq
  have hle := hloop_post.le_count
  have hprev := hloop_post.skipped
  have hfound := hloop_post.found
  refine ⟨idx, { ok_eq := ?_, le_count := hle, found := hfound, all_used := ?_ }⟩
  · unfold reasm.Reassembly.first_free
    rw [hss, bind_ok, hidx]
  · intro heq j hj hjl
    exact hprev j (Nat.zero_le _) (by rw [heq]; exact hj) hjl

end Engine

end IpLayerReassemble

/-! ### What these calls may do to the reassembly slots -/

namespace IpLayerMoves

open IpLayerReassemble (same_key_spec)

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem reasm_find_used {key : reasm.Key} {found : Usize}
    (ran : reasm.Reassembly.find mem r key = ok found) (inside : found ≠ r.count) :
    SlotOf mem r.slots found.val key.version := by
  unfold reasm.Reassembly.find at ran
  obtain ⟨table, taken, ran⟩ := Library.bind_ok_inv ran
  have loop : ∀ (i res : Usize), reasm.Reassembly.find_loop r.count key table i = ok res →
      res = r.count ∨ SlotOf mem r.slots res.val key.version := by
    apply reasm.Reassembly.find_loop.fixpoint_induct r.count key table
      (motive := fun f => ∀ i res, f i = ok res →
        res = r.count ∨ SlotOf mem r.slots res.val key.version)
    · exact Loop.answers_admissible1 _
    · intro f ih i res run
      dsimp only at run
      split at run
      · obtain ⟨slot, index, run⟩ := Library.bind_ok_inv run
        obtain ⟨used, phase, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, compared, run⟩ := Library.bind_ok_inv run
        split at run
        · rename_i hit
          cases Library.ok_inj run
          simp only [Bool.and_eq_true] at hit
          obtain ⟨_, same, equal⟩ := same_key_spec slot.key key
          cases Library.ok_inj (compared.symm.trans same)
          refine .inr ⟨slot, slot_read taken index, fun free => ?_, by rw [equal.mp hit.2]⟩
          rw [free] at phase; cases Library.ok_inj phase; exact absurd hit.1 (by simp)
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact ih _ _ run
      · cases Library.ok_inj run; exact .inl rfl
  exact (loop _ _ ran).resolve_left inside

theorem reasm_first_free_lt {i : Usize} (ran : reasm.Reassembly.first_free mem r = ok i)
    (found : i ≠ r.count) : i.val < r.count.val := by
  unfold reasm.Reassembly.first_free at ran
  obtain ⟨table, _, ran⟩ := Library.bind_ok_inv ran
  have loop : ∀ (i res : Usize), reasm.Reassembly.first_free_loop r.count table i = ok res →
      res = r.count ∨ res.val < r.count.val := by
    apply reasm.Reassembly.first_free_loop.fixpoint_induct r.count table
      (motive := fun f => ∀ i res, f i = ok res → res = r.count ∨ res.val < r.count.val)
    · exact Loop.answers_admissible1 _
    · intro f ih i res run
      dsimp only at run
      split at run
      · rename_i inside
        iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · cases Library.ok_inj run; exact .inr inside
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact ih _ _ run
      · cases Library.ok_inj run; exact .inl rfl
  exact (loop _ _ ran).resolve_left found

/-- What a slot looked for under `key` at `now` does to the table: a slot opened then times `ms`
from `now`; a place below the count is a slot in use, the count itself opens nothing. -/
structure SlotFound (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (setting now : U64)
    (version : reasm.Version) (r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Usize) : Prop where
  count : r'.count = r.count
  moves : SlotsMove mem setting now now r.slots r'.slots (version = .V4)
  used : i.val < r.count.val → SlotOf mem r'.slots i.val version
  none_ : ¬ i.val < r.count.val → SlotsKept mem r.slots r'.slots
  within : i.val ≤ r.count.val

end IpLayerMoves
