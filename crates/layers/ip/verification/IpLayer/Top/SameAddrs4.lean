import IpLayer.Effect.Host.Add4
import IpLayer.Lemmas.Wire
import Library

/-! # `Host::add4` reads the IPv4 addresses held and the room for them alone

Two hosts that hold the same IPv4 addresses, with the same room, answer alike when an address is
added, and hold the same addresses after it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- Two hosts that hold the same IPv4 addresses, in the same order, with the same room. -/
structure SameAddrs4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host other : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  count : other.v4_len = host.v4_len
  limits : other.address_limits = host.address_limits
  tables : ∃ rows rows', mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok rows ∧
    mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref other.v4 = ok rows' ∧ rows'.length = rows.length ∧
    rows'.val.take host.v4_len.val = rows.val.take host.v4_len.val

/-- What `add4` leaves of the table and the count, and the list it asks about. -/
private theorem add4_reads (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {rows : Slice Cidr4} {cidr : Cidr4} {added : Bool}
    (reads : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok rows)
    (run : Host.add4 mem host cidr = ok (added, after)) :
    ∃ next, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref after.v4 = ok next ∧
      next.length = rows.length ∧ after.address_limits = host.address_limits ∧
      (added = false → after.v4_len = host.v4_len ∧
        next.val.take host.v4_len.val = rows.val.take host.v4_len.val) ∧
      (added = true → after.v4_len.val = host.v4_len.val + 1 ∧
        next.val.take (host.v4_len.val + 1) = rows.val.take host.v4_len.val ++ [cidr]) ∧
      ((rows.length ≤ host.v4_len.val ∨ host.address_limits.1.val ≤ host.v4_len.val) ∧ added = false ∨
        (host.v4_len.val < rows.length ∧ host.v4_len.val < host.address_limits.1.val) ∧
          ∃ asked : Slice Cidr4, asked.val = rows.val.take host.v4_len.val ++ [cidr] ∧
            Ip.addrs_valid mem asked (Array.to_slice (Std.Array.empty Cidr6)) = ok added) := by
  obtain ⟨back, view, returns⟩ := laws.mut4 host.v4 rows reads
  rw [IpEffect.add4_eq, view, Std.bind_ok] at run
  change (if (decide (host.v4_len >= Slice.len rows) || decide (host.v4_len >= host.address_limits.fst)) = true
    then _ else _) = _ at run
  split at run
  · next full =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    simp only [Bool.or_eq_true, decide_eq_true_eq] at full
    exact ⟨rows, returns rows rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, nofun, .inl ⟨by
      rcases full with full | full
      · exact .inl (by have : (Slice.len rows).val ≤ host.v4_len.val := full; rwa [Slice.len_val] at this)
      · exact .inr full, rfl⟩⟩
  · next full =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at full
    have few : host.v4_len.val < rows.val.length := by
      have : ¬ (Slice.len rows).val ≤ host.v4_len.val := full.1
      rw [Slice.len_val] at this
      exact Nat.lt_of_not_le this
    have room : host.v4_len.val < host.address_limits.1.val := Nat.lt_of_not_le full.2
    obtain ⟨old, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨updated, write, run⟩ := Library.bind_ok_inv run
    obtain ⟨count, step, run⟩ := Library.bind_ok_inv run
    obtain ⟨asked, cut, run⟩ := Library.bind_ok_inv run
    obtain ⟨valid, asks, run⟩ := Library.bind_ok_inv run
    have one : count.val = host.v4_len.val + 1 := Library.add_val step
    have wrote : updated.val = rows.val.set host.v4_len.val cidr := by
      obtain ⟨found, writes, value⟩ := Library.ok_of_spec (Slice.update_spec rows host.v4_len cidr few)
      rw [Library.ok_inj (write.symm.trans writes), value]
      simp [Slice.set, Slice.setAtNat]
    have front : updated.val.take (host.v4_len.val + 1) = rows.val.take host.v4_len.val ++ [cidr] := by
      rw [wrote, List.take_add_one, List.take_set_of_le (Nat.le_refl _), List.getElem?_set_self few]
      rfl
    have size : updated.length = rows.length := by rw [Slice.length, wrote, List.length_set]
    have list : asked.val = rows.val.take host.v4_len.val ++ [cidr] := by
      obtain ⟨part, parts, value⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := count } updated
          (by change count.val ≤ updated.val.length; rw [wrote, List.length_set, one]; exact few))
      rw [Library.ok_inj (cut.symm.trans parts), ← front, ← one]
      simpa [List.slice] using value.1
    cases valid with
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨updated, returns updated size, size, rfl, nofun, fun _ => ⟨one, front⟩,
        .inr ⟨⟨few, room⟩, asked, list, asks⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨restored, restores, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      have again : restored.val = (rows.val.set host.v4_len.val cidr).set host.v4_len.val old := by
        obtain ⟨found, writes, value⟩ := Library.ok_of_spec (Slice.update_spec updated host.v4_len old
          (by change _ < updated.val.length; rw [wrote, List.length_set]; exact few))
        rw [Library.ok_inj (restores.symm.trans writes), value]
        simp [Slice.set, Slice.setAtNat, wrote]
      have same : restored.length = rows.length := by
        rw [Slice.length, again, List.length_set, List.length_set]
      refine ⟨restored, returns restored same, same, rfl, fun _ => ⟨rfl, ?_⟩, nofun,
        .inr ⟨⟨few, room⟩, asked, list, asks⟩⟩
      rw [again, List.take_set_of_le (Nat.le_refl _), List.take_set_of_le (Nat.le_refl _)]

/-- `Host::add4` answers alike on two hosts with the same addresses and room, and leaves them so. -/
theorem SameAddrs4.add4 (laws : MemLaws mem) {host other after after' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {cidr : Cidr4} {added added' : Bool} (same : SameAddrs4 mem host other)
    (run : Host.add4 mem host cidr = ok (added, after)) (run' : Host.add4 mem other cidr = ok (added', after')) :
    added' = added ∧ SameAddrs4 mem after after' := by
  obtain ⟨count, limits, rows, rows', reads, reads', size, held⟩ := same
  obtain ⟨next, nextReads, nextSize, nextLimits, no, yes, asks⟩ := add4_reads laws reads run
  obtain ⟨next', nextReads', nextSize', nextLimits', no', yes', asks'⟩ := add4_reads laws reads' run'
  rw [limits] at nextLimits' asks'
  rw [count] at no' yes' asks'
  rw [size] at asks'
  rw [held] at no' yes' asks'
  have answers : added' = added := by
    rcases asks with ⟨full, is⟩ | ⟨free, asked, list, valid⟩ <;>
      rcases asks' with ⟨full', is'⟩ | ⟨free', asked', list', valid'⟩
    · exact is'.trans is.symm
    · omega
    · omega
    · obtain rfl : asked' = asked := by apply Slice.ext; exact list'.trans list.symm
      exact Library.ok_inj (valid'.symm.trans valid)
  subst answers
  refine ⟨rfl, ?_, nextLimits'.trans nextLimits.symm, next, next', nextReads, nextReads',
    nextSize'.trans (size.trans nextSize.symm), ?_⟩ <;> cases added'
  · exact (no' rfl).1.trans (no rfl).1.symm
  · exact UScalar.eq_of_val_eq ((yes' rfl).1.trans (yes rfl).1.symm)
  · rw [(no rfl).1]
    exact (no' rfl).2.trans (no rfl).2.symm
  · rw [(yes rfl).1]
    exact (yes' rfl).2.trans (yes rfl).2.symm

#print axioms SameAddrs4.add4

end IpLayerTop
