import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportsPull
import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop

/-! # What the native report pulls keep

A pull that hands up a report changes the rows and the report slot. It keeps the
size limits, and it fills the slot with a size refusal only when it handed one up. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpReportPullKeeps

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsLm (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `Udp.refuse` touches one row and nothing else. -/
theorem udp_refuse_keeps {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsLm mem))
    {s s' : UdpState} {i : Usize} (run : Udp.refuse mem s i = ok s') :
    s' = { s with rows := s'.rows } ∧
    ∀ j, j ≠ i → (uRowsLm mem).row s'.rows j = (uRowsLm mem).row s.rows j := by
  unfold Udp.refuse at run
  obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    cases Library.ok_inj run
    exact ⟨rfl, fun j _ => by simp only [rows.none_back _ _ _ hMut]⟩
  | some sock =>
    obtain ⟨tx', _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨rfl, fun j hj => by
      simpa [hj] using (rows.law.write s.rows i sock back hMut { sock with tx := tx', wait_v6 := .None }).rows j⟩

private theorem udp_row_ne_unfit {i n : Usize} (inside : i.val < n.val) : i ≠ UNFIT := by
  intro eq
  unfold UNFIT at eq
  rw [eq] at inside
  scalar_tac

/-- `queue_failed_v6` never leaves a size refusal in a slot it found empty. -/
theorem udp_queue_failed_keeps {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsLm mem))
    {u v : UdpState} (free : u.send_error = none) (run : Udp.queue_failed_v6 mem u = ok v) :
    (v.size4_max = u.size4_max ∧ v.size6_max = u.size6_max) ∧
      (v.send_error = none ∨ v.send_error_at ≠ UNFIT) := by
  unfold Udp.queue_failed_v6 at run
  simp only [free, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨res, loop, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  suffices all : ∀ at_ res, Udp.queue_failed_v6_loop mem u.rows u.turn u.chosen u.source4 u.source6
      u.addresses u.size4_max u.size6_max none u.send_error_at u.ephemeral_key u.ephemeral_binds
      u.deferred_at u.bootstrap u.too_big u.config n at_ = ok res →
      (res.2.2.2.2.2.2.1 = u.size4_max ∧ res.2.2.2.2.2.2.2.1 = u.size6_max) ∧
        (res.2.2.2.2.2.2.2.2.1 = none ∨ res.2.2.2.2.2.2.2.2.2.1 ≠ UNFIT) from all 0#usize res loop
  clear loop
  apply Udp.queue_failed_v6_loop.fixpoint_induct mem u.rows u.turn u.chosen u.source4 u.source6
    u.addresses u.size4_max u.size6_max none u.send_error_at u.ephemeral_key u.ephemeral_binds
    u.deferred_at u.bootstrap u.too_big u.config n (motive := fun loop => ∀ at_ res, loop at_ = ok res →
      (res.2.2.2.2.2.2.1 = u.size4_max ∧ res.2.2.2.2.2.2.2.1 = u.size6_max) ∧
        (res.2.2.2.2.2.2.2.2.1 = none ∨ res.2.2.2.2.2.2.2.2.2.1 ≠ UNFIT))
  · exact Loop.answers_admissible1 _
  · intro loop ih at_ res step
    dsimp only at step
    split at step
    · rename_i lt
      obtain ⟨o, _, step⟩ := Library.bind_ok_inv step
      cases o with
      | none => obtain ⟨_, _, step⟩ := Library.bind_ok_inv step; exact ih _ res step
      | some s =>
        obtain ⟨b, _, step⟩ := Library.bind_ok_inv step
        split at step
        · split at step
          · obtain ⟨popped, refused, step⟩ := Library.bind_ok_inv step
            obtain rfl := Library.ok_inj step
            have frame := (udp_refuse_keeps rows refused).1
            refine ⟨⟨by rw [frame], by rw [frame]⟩, .inr (udp_row_ne_unfit lt)⟩
          · obtain ⟨_, _, step⟩ := Library.bind_ok_inv step; exact ih _ res step
        · obtain ⟨_, _, step⟩ := Library.bind_ok_inv step; exact ih _ res step
    · obtain rfl := Library.ok_inj step
      exact ⟨⟨rfl, rfl⟩, .inl rfl⟩

/-- `queue_failed_v6` does nothing when the slot is filled. -/
theorem udp_queue_failed_filled {mem : memory.Memory UM U P Rows Addr} {u v : UdpState}
    (filled : u.send_error ≠ none) (run : Udp.queue_failed_v6 mem u = ok v) : v = u := by
  unfold Udp.queue_failed_v6 at run
  cases slot : u.send_error with
  | none => exact (filled slot).elim
  | some _ =>
    simp only [slot, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
    exact (Library.ok_inj run).symm

theorem udp_drop_unfit_count {mem : memory.Memory UM U P Rows Addr} {u v : UdpState}
    (run : Udp.drop_unfit mem u = ok v) : ∃ n, (uRowsLm mem).count u.rows = ok n := by
  unfold Udp.drop_unfit at run
  obtain ⟨n, count, _⟩ := Library.bind_ok_inv run
  exact ⟨n, count⟩

theorem udp_drop_unfit_sizes {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsLm mem))
    {u v : UdpState} (run : Udp.drop_unfit mem u = ok v) :
    v.size4_max = u.size4_max ∧ v.size6_max = u.size6_max := by
  obtain ⟨n, count⟩ := udp_drop_unfit_count run
  cases drop_unfit_exact mem count run with
  | none _ same_ => rw [same_]; exact ⟨rfl, rfl⟩
  | dropped _ _ _ _ _ _ _ _ _ refuse _ _ next =>
    rw [next]
    have frame := (udp_refuse_keeps rows refuse).1
    exact ⟨by rw [frame], by rw [frame]⟩

/-- The pull that hands up a size refusal, as its two native calls. -/
theorem udp_pull_unfit {mem : memory.Memory UM U P Rows Addr} {u v : UdpState} {now : U64}
    {p : layer.Pulled Ab} (owed : u.send_error ≠ none) (unfit : u.send_error_at = UNFIT)
    (run : (UdpTakes mem).pull u now = ok (p, v)) :
    p = .Up (.Sent (.Refused .DoesNotFit)) ∧ ∃ mid,
      Udp.drop_unfit mem { u with send_error := none } = ok mid ∧ Udp.queue_failed_v6 mem mid = ok v := by
  obtain ⟨why, slot⟩ := Option.ne_none_iff_exists'.mp owed
  dsimp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at run
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  rw [slot] at run
  dsimp only at run
  rw [ite_eq_left unfit] at run
  obtain ⟨mid, dropped, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, failed, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨rfl, mid, dropped, failed⟩

/-- The pull that hands up any other refusal. -/
theorem udp_pull_other {mem : memory.Memory UM U P Rows Addr} {u v : UdpState} {now : U64}
    {p : layer.Pulled Ab} (owed : u.send_error ≠ none) (other : u.send_error_at ≠ UNFIT)
    (run : (UdpTakes mem).pull u now = ok (p, v)) :
    (∃ why, p = .Up (.IpResult (some u.send_error_at) (.Refused why))) ∧
      Udp.queue_failed_v6 mem { u with send_error := none } = ok v := by
  obtain ⟨why, slot⟩ := Option.ne_none_iff_exists'.mp owed
  rw [pull_ip_refusal_effect mem u now slot other] at run
  obtain ⟨_, failed, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨⟨why, rfl⟩, failed⟩

theorem udp_pull_owed_keeps {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsLm mem))
    {u v : UdpState} {now : U64} {p : layer.Pulled Ab} (owed : u.send_error ≠ none)
    (run : (UdpTakes mem).pull u now = ok (p, v)) :
    (v.size4_max = u.size4_max ∧ v.size6_max = u.size6_max) ∧
      (u.send_error_at ≠ UNFIT → v.send_error = none ∨ v.send_error_at ≠ UNFIT) := by
  by_cases unfit : u.send_error_at = UNFIT
  · obtain ⟨_, mid, dropped, failed⟩ := udp_pull_unfit owed unfit run
    refine ⟨?_, fun other => (other unfit).elim⟩
    have first := udp_drop_unfit_sizes rows dropped
    by_cases free : mid.send_error = none
    · have next := (udp_queue_failed_keeps rows free failed).1
      exact ⟨next.1.trans first.1, next.2.trans first.2⟩
    · rw [udp_queue_failed_filled free failed]; exact first
  · have keeps := udp_queue_failed_keeps rows rfl (udp_pull_other owed unfit run).2
    exact ⟨keeps.1, fun _ => keeps.2⟩

theorem UdpReportPulls.keeps {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsLm mem))
    {now : U64} {u v : UdpState} {answers : List Ab} (pulls : UdpReportPulls mem now u v answers) :
    (v.size4_max = u.size4_max ∧ v.size6_max = u.size6_max) ∧
      (u.send_error = none ∨ u.send_error_at ≠ UNFIT → v.send_error = none ∨ v.send_error_at ≠ UNFIT) := by
  induction pulls with
  | nil => exact ⟨⟨rfl, rfl⟩, id⟩
  | cons owed pulled _ ih =>
    have one := udp_pull_owed_keeps rows owed pulled
    exact ⟨⟨ih.1.1.trans one.1.1, ih.1.2.trans one.1.2⟩,
      fun other => ih.2 (one.2 (other.resolve_left owed))⟩

/-- The last of a list of pulls. -/
theorem UdpReportPulls.last {mem : memory.Memory UM U P Rows Addr} {now : U64} {u v : UdpState}
    {answers : List Ab} (pulls : UdpReportPulls mem now u v answers) {k : Nat}
    (count : answers.length = k + 1) :
    ∃ prior before report, UdpReportPulls mem now u prior before ∧ before.length = k ∧
      prior.send_error ≠ none ∧ (UdpTakes mem).pull prior now = ok (.Up report, v) := by
  induction pulls generalizing k with
  | nil => cases count
  | @cons u mid out report reports owed pulled rest ih =>
    cases reports with
    | nil =>
      cases rest
      exact ⟨u, [], report, .nil u, by simpa using count, owed, pulled⟩
    | cons r rs =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at count; omega⟩
      obtain ⟨prior, before, last, pulls, len, owed', pulled'⟩ := ih (k := k) (by simpa using count)
      exact ⟨prior, report :: before, last, .cons owed pulled pulls, by simp [len], owed', pulled'⟩

/-- The same number of pulls reaches the same state. -/
theorem UdpReportPulls.unique {mem : memory.Memory UM U P Rows Addr} {now : U64} {u v v' : UdpState}
    {answers answers' : List Ab} (one : UdpReportPulls mem now u v answers)
    (two : UdpReportPulls mem now u v' answers') (count : answers.length = answers'.length) :
    v = v' := by
  induction one generalizing answers' with
  | nil => cases two with
    | nil => rfl
    | cons => simp at count
  | cons _ pulled _ ih => cases two with
    | nil => simp at count
    | cons _ pulled' rest' =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (pulled.symm.trans pulled')
      exact ih rest' (by simpa using count)

end UdpReportPullKeeps

#print axioms UdpReportPulls.keeps
#print axioms UdpReportPulls.last
#print axioms UdpReportPulls.unique

end StackGlue.Poll
