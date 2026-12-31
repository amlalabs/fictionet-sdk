import TcpLayer.Lemmas.Handshake.Open.OwedPair
import TcpLayer.Lemmas.RowsInvPlus.Host.FlushResets
import TcpLayer.Top.Join.NamesKept

/-! # The resets that leave before the SYN of an active OPEN, in the log

They are the resets of ABORTs not sent yet that were for the OPEN's place, or for its pair. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusHost

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {t n : Nat}

/-- The host's queue has room for the resets that leave before the SYN of an active OPEN of `ends` in the place `at_`. -/
def ResetsFit (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (ends : conn.Ends) : Prop :=
  ∀ resets, Tcp.resets_first mem s at_ ends = ok resets →
    s.owed_len.val + resets.val ≤ ((owedLaw laws).view s.owed).length

/-- The reset that the row of the place owes is one of them. -/
theorem ResetsFit.own {at_ : Usize} {ends : conn.Ends} {row : conn.Conn Bf Rn} (fits : ResetsFit laws s at_ ends)
    (slot : SlotSome mem s at_ row) (owes : row.reset ≠ .None) : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
  obtain ⟨_, counted, inside, read⟩ := slot
  obtain ⟨resets, run, one⟩ := resets_first_pos laws counted inside read owes ends
  have := fits resets run
  omega

/-- The reset of the row `i` leaves before the SYN. -/
private def Leaves (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (ends : conn.Ends)
    (i : Usize) (n : Nat) : Prop :=
  ∃ row e sq tos hop tsP tsV tsE, SlotSome mem s i row ∧ row.reset = .Owed e sq tos hop tsP tsV tsE ∧
    (i = at_ ∨ e = ends) ∧ n = slotRecordId i row

private theorem step_iff {count i : Usize} (laws : TcpStorageLaws mem)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) (inside : i.val < count.val)
    (at_ : Usize) (ends : conn.Ends) :
    resetFirstSteps mem s at_ ends t i = [] ∧ (∀ n, ¬ Leaves mem s at_ ends i n) ∨
      ∃ n, resetFirstSteps mem s at_ ends t i = [.flushAbort t n] ∧ ∀ n', Leaves mem s at_ ends i n' ↔ n' = n := by
  obtain ⟨b, first, is⟩ := reset_first_spec laws s.rows i at_ ends
  have steps := resetFirstSteps_eq (t := t) first
  rw [usize_ofNat_val] at steps
  cases b with
  | false =>
    refine .inl ⟨steps, ?_⟩
    rintro n ⟨row, e, sq, tos, hop, tsP, tsV, tsE, ⟨_, _, _, read⟩, owes, here, -⟩
    exact nomatch is.mpr ⟨row, e, sq, tos, hop, tsP, tsV, tsE, read, owes, here⟩
  | true =>
    obtain ⟨row, e, sq, tos, hop, tsP, tsV, tsE, read, owes, here⟩ := is.mp rfl
    obtain ⟨_, _, _, _, _, _, _, _, read', -, named⟩ := reset_first_owes (t := t) laws first
    cases Library.ok_inj (read.symm.trans read')
    refine .inr ⟨slotRecordId i row, steps.trans named, fun n => ⟨?_, fun is =>
      ⟨row, e, sq, tos, hop, tsP, tsV, tsE, ⟨count, counted, inside, read⟩, owes, here, is⟩⟩⟩
    rintro ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, seen⟩, -, -, is⟩
    cases Library.ok_inj (read.symm.trans seen)
    exact is

private theorem steps_names {count : Usize} (laws : TcpStorageLaws mem)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (at_ : Usize) (ends : conn.Ends) :
    (resetsFirstSteps mem s at_ ends t).Nodup ∧
      ∀ n, .flushAbort t n ∈ resetsFirstSteps mem s at_ ends t ↔ ∃ i, Leaves mem s at_ ends i n := by
  have small := count.hBounds
  have place {i : Nat} (inside : i ∈ List.range count.val) : (⟨BitVec.ofNat _ i⟩ : Usize).val = i :=
    BitVec.toNat_ofNat .. |>.trans (Nat.mod_eq_of_lt ((List.mem_range.mp inside).trans small))
  have one {i : Nat} (inside : i ∈ List.range count.val) :=
    step_iff (t := t) (i := ⟨BitVec.ofNat _ i⟩) laws counted (by rw [place inside]; exact List.mem_range.mp inside) at_ ends
  simp only [resetsFirstSteps, counted, Result.match.ok]
  refine ⟨List.nodup_flatMap.mpr ⟨fun i inside => ?_, ?_⟩, fun n => ?_⟩
  · rcases one inside with ⟨none_, -⟩ | ⟨_, some_, -⟩
    · rw [none_]; exact List.nodup_nil
    · rw [some_]; exact List.nodup_singleton _
  · refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun i inside j inside' other e (here : e ∈ resetFirstSteps ..)
      (there : e ∈ resetFirstSteps ..) => other ?_
    rcases one inside with ⟨none_, -⟩ | ⟨n, some_, is⟩
    · rw [none_] at here; cases here
    rcases one inside' with ⟨none_, -⟩ | ⟨n', some_', is'⟩
    · rw [none_] at there; cases there
    rw [some_, List.mem_singleton] at here
    rw [some_', List.mem_singleton] at there
    obtain rfl : n = n' := by cases here.symm.trans there; rfl
    obtain ⟨row, _, _, _, _, _, _, _, -, -, -, named⟩ := (is n).mpr rfl
    obtain ⟨row', _, _, _, _, _, _, _, -, -, -, named'⟩ := (is' n).mpr rfl
    rw [← place inside, ← place inside', ← slotRecordId_row _ row, ← slotRecordId_row _ row', ← named, ← named']
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, inside, here⟩
      rcases one inside with ⟨none_, -⟩ | ⟨n', some_, is⟩
      · rw [none_] at here; cases here
      · rw [some_, List.mem_singleton] at here
        cases here
        exact ⟨_, (is n).mpr rfl⟩
    · rintro ⟨i, leaves⟩
      obtain ⟨_, _, _, _, _, _, _, _, ⟨count', counted', inside, -⟩, -⟩ := id leaves
      cases Library.ok_inj (counted.symm.trans counted')
      refine ⟨i.val, List.mem_range.mpr inside, ?_⟩
      rw [usize_ofNat_val]
      rcases step_iff (t := t) laws counted inside at_ ends with ⟨-, none_⟩ | ⟨n', some_, is⟩
      · exact absurd leaves (none_ n)
      · rw [some_, (is n).mp leaves]; exact List.mem_singleton_self _

/-- The resets of ABORTs in the log that are for the place `at_` or between `ends`: as many as leave before the SYN. -/
theorem resetsFit_iff (queue : HostOwedMatch mem laws s l)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (at_ : Usize) (ends : conn.Ends) :
    ∃ st, owedState l = some st ∧ (¬ ResetsFit laws s at_ ends ↔
      ∃ first : List (Nat × QueuedReply), first.Sublist st.aborts ∧
      (∀ a ∈ first, nameRow a.1 = at_.val ∨ a.2.pair = endsToPair ends) ∧
      ((owedLaw laws).view s.owed).length < st.replies.length + first.length) := by
  classical
  obtain ⟨count, counted⟩ := counted
  obtain ⟨st, state, length, -, apart, forth, back⟩ := queue
  obtain ⟨resets, run, many⟩ := resets_first_spec laws s counted at_ ends 0
  obtain ⟨once, names⟩ := steps_names (t := 0) laws counted at_ ends
  have pair {nm e sq tos hop tsP tsV tsE entry} (inside : (nm, entry) ∈ st.aborts)
      (same : OwedItemMatches (abortResetOwed e sq tos hop tsP tsV tsE) entry) : entry.pair = endsToPair e :=
    TcpLayerTopHandshakeOpen.pair_of_matches same fun a diffserv seg bs is =>
      absurd (is ▸ inside) ((queueAnswers state).2 nm a diffserv seg bs)
  let first := st.aborts.filter fun a => nameRow a.1 = at_.val ∨ a.2.pair = endsToPair ends
  have distinct : (first.map Prod.fst).Nodup := apart.sublist (List.filter_sublist.map _)
  have as_many : first.length = resets.val := by
    rw [many, ← List.length_map (fun a : Nat × QueuedReply => (CallsEv.flushAbort 0 a.1 : CallsEv Msg))]
    refine ((List.perm_ext_iff_of_nodup ?_ once).mpr fun e => ?_).length_eq
    · have := distinct.map (f := fun n => (CallsEv.flushAbort 0 n : CallsEv Msg)) fun _ _ same => by cases same; rfl
      rwa [List.map_map] at this
    · constructor
      · intro there
        obtain ⟨⟨nm, entry⟩, inside, rfl⟩ := List.mem_map.mp there
        obtain ⟨inside, here⟩ := List.mem_filter.mp inside
        obtain ⟨i, row, e, sq, tos, hop, tsP, tsV, tsE, slot, rfl, owes, same⟩ := forth nm entry inside
        refine (names _).mpr ⟨i, row, e, sq, tos, hop, tsP, tsV, tsE, slot, owes, ?_, rfl⟩
        exact (of_decide_eq_true here).imp (fun place => UScalar.eq_of_val_eq ((slotRecordId_row ..).symm.trans place))
          fun goes => TcpLayerTopHandshakeOpen.endsToPair_inj ((pair inside same).symm.trans goes)
      · intro there
        obtain ⟨n, rfl⟩ := flushAbort_of_mem_resetsFirst there
        obtain ⟨i, row, e, sq, tos, hop, tsP, tsV, tsE, slot, owes, here, rfl⟩ := (names n).mp there
        obtain ⟨entry, inside, same⟩ := back i row e sq tos hop tsP tsV tsE slot owes
        refine List.mem_map.mpr ⟨(slotRecordId i row, entry), List.mem_filter.mpr ⟨inside, decide_eq_true ?_⟩, rfl⟩
        rcases here with rfl | rfl
        · exact .inl (slotRecordId_row ..)
        · exact .inr (pair inside same)
  refine ⟨st, state, ⟨fun no => ⟨first, List.filter_sublist, fun a there => ?_, ?_⟩, ?_⟩⟩
  · exact of_decide_eq_true (List.mem_filter.mp there).2
  · rw [length, as_many]
    exact Nat.lt_of_not_le fun fits => no fun other run' => Library.ok_inj (run.symm.trans run') ▸ fits
  · rintro ⟨some_, sub, all, more⟩ fits
    have := fits resets run
    have : some_.length ≤ first.length := (List.filter_eq_self.mpr fun a there => decide_eq_true (all a there)) ▸
      (sub.filter fun a => decide (nameRow a.1 = at_.val ∨ a.2.pair = endsToPair ends)).length_le
    omega

end TcpLayerAnswers
