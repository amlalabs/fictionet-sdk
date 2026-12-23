import StackProofs.Top.Glue.PollEntryUdpSizeNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingRefill

/-! # Native size drops and failed heads on a table without its lookups

Neither `drop_unfit` nor `queue_failed_v6` reads a wait but to ask whether it
failed. So on a table with no failed lookup each takes the same entry as on the
table with those lookups taken off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSc (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- One native scan that filled the free report slot or wrote nothing: from `s`
to `s'` on the real table, and from `p` to `p'` on the one without `lookups`. -/
inductive UdpScanCleared (mem : memory.Memory UM U P Rows Addr) (lookups : ColdWildcardLookups)
    (s s' p p' : UdpState) : Prop where
  | idle (stays : s' = s) (staysP : p' = p)
  | took (i : Usize) (full : s'.send_error ≠ none)
      (reports : p'.send_error = s'.send_error ∧ p'.send_error_at = s'.send_error_at)
      (other : ∀ j, j ≠ i → (uRowsSc mem).row p'.rows j = (uRowsSc mem).row p.rows j)
      (cleared : UdpLookupsCleared mem (lookups.set i .none) s' p')

/-- The two results of a loop, put back in a host. -/
private def loopUdp (r : Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
      Option Nr × Usize × Std.Array U8 32#usize × U64 × U64 × BootstrapMode UM ×
      Option fictionet_interface_datagrams.TooBig ×
        fictionet_layer_udp.memory.Config) : UdpState :=
  { rows := r.1, turn := r.2.1, chosen := r.2.2.1, source4 := r.2.2.2.1,
    source6 := r.2.2.2.2.1, addresses := r.2.2.2.2.2.1, size4_max := r.2.2.2.2.2.2.1,
    size6_max := r.2.2.2.2.2.2.2.1, send_error := r.2.2.2.2.2.2.2.2.1,
    send_error_at := r.2.2.2.2.2.2.2.2.2.1, ephemeral_key := r.2.2.2.2.2.2.2.2.2.2.1,
    ephemeral_binds := r.2.2.2.2.2.2.2.2.2.2.2.1, deferred_at := r.2.2.2.2.2.2.2.2.2.2.2.2.1,
    bootstrap := r.2.2.2.2.2.2.2.2.2.2.2.2.2.1, too_big := r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, config :=
    r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

private def waitFailed : WaitV6 → Result Bool
  | .None => ok false
  | .Resolving _ => ok false
  | .Failed => ok true

/-- A row reads as failed on both tables or on neither. -/
private theorem clear_failed {mem : memory.Memory UM U P Rows Addr} {lookups : ColdWildcardLookups}
    {s p : UdpState} (cleared : UdpLookupsCleared mem lookups s p) (sound : ∀ i hop, lookups i ≠ .failed hop)
    {i : Usize} {sock : Socket U P} (read : (uRowsSc mem).row s.rows i = ok (some sock)) :
    waitFailed ((lookups i).clear sock).wait_v6 = waitFailed sock.wait_v6 := by
  have wait := cleared.waits i sock
  cases l : lookups i with
  | none => rfl
  | failed hop => exact (sound i hop l).elim
  | resolving hop =>
    rw [wait (by rw [l]; intro h; cases h) read, l]; rfl

/-- `refuse` on both tables. -/
private theorem refuse_other {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsSc mem))
    {p p' : UdpState} {i : Usize} (run : Udp.refuse mem p i = ok p') :
    ∀ j, j ≠ i → (uRowsSc mem).row p'.rows j = (uRowsSc mem).row p.rows j := by
  unfold Udp.refuse at run
  obtain ⟨o, back, acc⟩ := laws.law.agree p.rows i
  rw [acc.row_mut, Std.bind_ok, Std.uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain rfl := Library.ok_inj run
    intro j _
    change (uRowsSc mem).row (back none) j = _
    rw [laws.none_back _ _ _ acc.row_mut]
  | some sock =>
    obtain ⟨tx, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    intro j other
    have w := laws.law.write _ _ _ _ acc.row_mut { sock with tx := tx, wait_v6 := .None }
    simpa [other] using w.rows j

theorem udp_drop_unfit_cleared {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsSc mem))
    {lookups : ColdWildcardLookups} {s s' p : UdpState}
    (cleared : UdpLookupsCleared mem lookups s p) (sound : ∀ i hop, lookups i ≠ .failed hop)
    (run : Udp.drop_unfit mem s = ok s') :
    ∃ p', Udp.drop_unfit mem p = ok p' ∧ UdpScanCleared mem lookups s s' p p' := by
  obtain ⟨rowsP, rfl⟩ : ∃ rowsP, p = { s with rows := rowsP } := ⟨_, cleared.frame⟩
  unfold Udp.drop_unfit at run ⊢
  obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
  have countedP : (uRowsSc mem).count rowsP = ok count := cleared.count.trans counted
  obtain ⟨res, loop, back⟩ := Library.bind_ok_inv run
  simp only [countedP, Std.bind_ok]
  have all : ∀ at_ res,
      Udp.drop_unfit_loop mem s.rows s.turn s.chosen s.source4 s.source6 s.addresses
        s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key
        s.ephemeral_binds s.deferred_at s.bootstrap s.too_big s.config count at_ = ok res →
      ∃ resP, Udp.drop_unfit_loop mem rowsP s.turn s.chosen s.source4 s.source6 s.addresses
        s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key
        s.ephemeral_binds s.deferred_at s.bootstrap s.too_big s.config count at_ = ok resP ∧
        UdpScanCleared mem lookups s (loopUdp res) { s with rows := rowsP } (loopUdp resP) := by
    apply Udp.drop_unfit_loop.fixpoint_induct mem s.rows s.turn s.chosen s.source4 s.source6
      s.addresses s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key
      s.ephemeral_binds s.deferred_at s.bootstrap s.too_big s.config count
      (motive := fun loop => ∀ at_ res, loop at_ = ok res → ∃ resP,
        Udp.drop_unfit_loop mem rowsP s.turn s.chosen s.source4 s.source6 s.addresses
          s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key
          s.ephemeral_binds s.deferred_at s.bootstrap s.too_big s.config count at_ = ok resP ∧
        UdpScanCleared mem lookups s (loopUdp res) { s with rows := rowsP } (loopUdp resP))
    · exact Loop.answers_admissible1 _
    · intro loop ih at_ res step
      dsimp only at step
      rw [Udp.drop_unfit_loop]
      split at step
      · rename_i inside
        rw [ite_eq_left inside]
        obtain ⟨place, read, step⟩ := Library.bind_ok_inv step
        cases place with
        | none =>
          obtain ⟨at1, add, step⟩ := Library.bind_ok_inv step
          simp only [cleared.none_fwd read, Std.bind_ok, add]
          exact ih at1 res step
        | some sock =>
          have wait := clear_failed cleared sound read
          simp only [cleared.fwd read, Std.bind_ok, ColdWildcardLookup.clear_tx]
          change Std.bind (waitFailed sock.wait_v6) _ = _ at step
          change ∃ resP, Std.bind (waitFailed ((lookups at_).clear sock).wait_v6) _ = ok resP ∧ _
          rw [wait]
          obtain ⟨b, failed, step⟩ := Library.bind_ok_inv step
          rw [failed, Std.bind_ok]
          split at step
          · rename_i isFailed
            obtain ⟨at1, add, step⟩ := Library.bind_ok_inv step
            simp only [isFailed, ↓reduceIte, add, Std.bind_ok]
            exact ih at1 res step
          · rename_i notFailed
            rw [ite_eq_right notFailed]
            obtain ⟨front, first, step⟩ := Library.bind_ok_inv step
            simp only [first, Std.bind_ok]
            cases front with
            | none =>
              obtain ⟨at1, add, step⟩ := Library.bind_ok_inv step
              simp only [add, Std.bind_ok]
              exact ih at1 res step
            | some m =>
              obtain ⟨fits, fit, step⟩ := Library.bind_ok_inv step
              simp only [fit, Std.bind_ok]
              split at step
              · rename_i yes
                obtain ⟨at1, add, step⟩ := Library.bind_ok_inv step
                simp only [yes, ↓reduceIte, add, Std.bind_ok]
                exact ih at1 res step
              · rename_i no
                obtain ⟨limit, lim, step⟩ := Library.bind_ok_inv step
                obtain ⟨self, refuse, step⟩ := Library.bind_ok_inv step
                obtain ⟨len, long, step⟩ := Library.bind_ok_inv step
                obtain rfl := Library.ok_inj step
                obtain ⟨frame, rows', refuseP, after⟩ :=
                  udp_refuse_cleared laws (s := s) (rows := rowsP) cleared refuse
                have refuseP' : Udp.refuse mem { s with rows := rowsP } at_ = ok { s with rows := rows' } := refuseP
                rw [ite_eq_right no, lim, Std.bind_ok]
                refine ⟨_, by rw [refuseP', Std.bind_ok, long, Std.bind_ok], ?_⟩
                have other := refuse_other laws refuseP'
                refine .took at_ (by simp [loopUdp]) ⟨rfl, rfl⟩ other ?_
                rw [frame] at after ⊢
                exact after.with_report _ _
      · rename_i outside
        obtain rfl := Library.ok_inj step
        rw [ite_eq_right outside]
        exact ⟨_, rfl, .idle rfl rfl⟩
  obtain ⟨resP, loopP, scan⟩ := all 0#usize res loop
  obtain rfl := Library.ok_inj back
  exact ⟨loopUdp resP, by rw [loopP, Std.bind_ok]; rfl, scan⟩

theorem udp_queue_failed_cleared {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsSc mem))
    {lookups : ColdWildcardLookups} {s s' p : UdpState}
    (cleared : UdpLookupsCleared mem lookups s p) (sound : ∀ i hop, lookups i ≠ .failed hop)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    ∃ p', Udp.queue_failed_v6 mem p = ok p' ∧ UdpScanCleared mem lookups s s' p p' := by
  obtain ⟨rowsP, rfl⟩ : ∃ rowsP, p = { s with rows := rowsP } := ⟨_, cleared.frame⟩
  unfold Udp.queue_failed_v6 at run ⊢
  dsimp only at run ⊢
  split at run
  · rename_i full
    obtain rfl := Library.ok_inj run
    rw [ite_eq_left full]
    exact ⟨_, rfl, .idle rfl rfl⟩
  rename_i free
  rw [ite_eq_right free]
  obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
  have countedP : (uRowsSc mem).count rowsP = ok count := cleared.count.trans counted
  obtain ⟨res, loop, back⟩ := Library.bind_ok_inv run
  simp only [countedP, Std.bind_ok]
  have all : ∀ at_ res,
      Udp.queue_failed_v6_loop mem s.rows s.turn s.chosen s.source4 s.source6 s.addresses
        s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key
        s.ephemeral_binds s.deferred_at s.bootstrap s.too_big s.config count at_ = ok res →
      ∃ resP, Udp.queue_failed_v6_loop mem rowsP s.turn s.chosen s.source4 s.source6 s.addresses
        s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key
        s.ephemeral_binds s.deferred_at s.bootstrap s.too_big s.config count at_ = ok resP ∧
        UdpScanCleared mem lookups s (loopUdp res) { s with rows := rowsP } (loopUdp resP) := by
    apply Udp.queue_failed_v6_loop.fixpoint_induct mem s.rows s.turn s.chosen s.source4 s.source6
      s.addresses s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key
      s.ephemeral_binds s.deferred_at s.bootstrap s.too_big s.config count
      (motive := fun loop => ∀ at_ res, loop at_ = ok res → ∃ resP,
        Udp.queue_failed_v6_loop mem rowsP s.turn s.chosen s.source4 s.source6 s.addresses
          s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key
          s.ephemeral_binds s.deferred_at s.bootstrap s.too_big s.config count at_ = ok resP ∧
        UdpScanCleared mem lookups s (loopUdp res) { s with rows := rowsP } (loopUdp resP))
    · exact Loop.answers_admissible1 _
    · intro loop ih at_ res step
      dsimp only at step
      rw [Udp.queue_failed_v6_loop]
      split at step
      · rename_i inside
        rw [ite_eq_left inside]
        obtain ⟨place, read, step⟩ := Library.bind_ok_inv step
        cases place with
        | none =>
          obtain ⟨at1, add, step⟩ := Library.bind_ok_inv step
          simp only [cleared.none_fwd read, Std.bind_ok, add]
          exact ih at1 res step
        | some sock =>
          have wait := clear_failed cleared sound read
          simp only [cleared.fwd read, Std.bind_ok, ColdWildcardLookup.clear_tx]
          change Std.bind (waitFailed sock.wait_v6) _ = _ at step
          change ∃ resP, Std.bind (waitFailed ((lookups at_).clear sock).wait_v6) _ = ok resP ∧ _
          rw [wait]
          obtain ⟨b, failed, step⟩ := Library.bind_ok_inv step
          rw [failed, Std.bind_ok]
          split at step
          · rename_i isFailed
            rw [ite_eq_left isFailed]
            split at step
            · rename_i filled
              rw [ite_eq_left filled]
              obtain ⟨self, refuse, step⟩ := Library.bind_ok_inv step
              obtain rfl := Library.ok_inj step
              obtain ⟨frame, rows', refuseP, after⟩ :=
                udp_refuse_cleared laws (s := s) (rows := rowsP) cleared refuse
              have refuseP' : Udp.refuse mem { s with rows := rowsP } at_ = ok { s with rows := rows' } := refuseP
              refine ⟨_, by rw [refuseP', Std.bind_ok], ?_⟩
              have other := refuse_other laws refuseP'
              refine .took at_ (by simp [loopUdp]) ⟨rfl, rfl⟩ other ?_
              rw [frame] at after ⊢
              exact after.with_report _ _
            · rename_i empty
              obtain ⟨at1, add, step⟩ := Library.bind_ok_inv step
              rw [ite_eq_right empty, add, Std.bind_ok]
              exact ih at1 res step
          · rename_i notFailed
            obtain ⟨at1, add, step⟩ := Library.bind_ok_inv step
            rw [ite_eq_right notFailed, add, Std.bind_ok]
            exact ih at1 res step
      · rename_i outside
        obtain rfl := Library.ok_inj step
        rw [ite_eq_right outside]
        exact ⟨_, rfl, .idle rfl rfl⟩
  obtain ⟨resP, loopP, scan⟩ := all 0#usize res loop
  obtain rfl := Library.ok_inj back
  exact ⟨loopUdp resP, by rw [loopP, Std.bind_ok]; rfl, scan⟩

/-- Native `set_sizes` with the report slot empty. -/
theorem udp_set_sizes_cleared {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsSc mem))
    {lookups : ColdWildcardLookups} {s s' p : UdpState} {z4 z6 : Usize}
    (cleared : UdpLookupsCleared mem lookups s p) (sound : ∀ i hop, lookups i ≠ .failed hop)
    (free : s.send_error = none) (run : Udp.set_sizes mem s z4 z6 = ok s') :
    ∃ p', Udp.set_sizes mem p z4 z6 = ok p' ∧
      UdpScanCleared mem lookups { s with size4_max := z4, size6_max := z6 } s'
        { p with size4_max := z4, size6_max := z6 } p' := by
  obtain ⟨rowsP, rfl⟩ : ∃ rowsP, p = { s with rows := rowsP } := ⟨_, cleared.frame⟩
  have drop : ∀ rows, Udp.set_sizes mem { s with rows := rows } z4 z6 =
      Udp.drop_unfit mem { s with rows := rows, size4_max := z4, size6_max := z6 } := fun rows => by
    unfold Udp.set_sizes
    simp only [free, core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
  rw [drop]
  exact udp_drop_unfit_cleared laws ⟨rfl, cleared.count, cleared.row, cleared.waits⟩ sound ((drop s.rows).symm.trans run)

/-- A native pull with a report owed gives the same report on both tables. -/
theorem udp_pull_owed_cleared {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsSc mem))
    {lookups : ColdWildcardLookups} {s s' p : UdpState} {why : Nr} {now : U64} {answer : layer.Pulled Ab}
    (cleared : UdpLookupsCleared mem lookups s p) (sound : ∀ i hop, lookups i ≠ .failed hop)
    (owed : s.send_error = some why) (pull : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem).pull s now = ok (answer, s')) :
    ∃ p', (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem).pull p now = ok (answer, p') ∧
      UdpScanCleared mem lookups { s with send_error := none } s' { p with send_error := none } p' := by
  obtain ⟨rowsP, rfl⟩ : ∃ rowsP, p = { s with rows := rowsP } := ⟨_, cleared.frame⟩
  have emptied : UdpLookupsCleared mem lookups { s with send_error := none }
      { s with rows := rowsP, send_error := none } := ⟨rfl, cleared.count, cleared.row, cleared.waits⟩
  change Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem s now = ok (answer, s') at pull
  change ∃ p', Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem { s with rows := rowsP } now = ok (answer, p') ∧ _
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at pull ⊢
  simp only [owed] at pull ⊢
  by_cases unfit : s.send_error_at = UNFIT
  · simp only [unfit, ↓reduceIte] at pull ⊢
    obtain ⟨mid, dropped, pull⟩ := Library.bind_ok_inv pull
    obtain ⟨last, failed, pull⟩ := Library.bind_ok_inv pull
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj pull
    have stays : ({ s with send_error := none, send_error_at := UNFIT } : UdpState) =
        { s with send_error := none } := by rw [← unfit]
    have staysP : ({ s with rows := rowsP, send_error := none, send_error_at := UNFIT } : UdpState) =
        { s with rows := rowsP, send_error := none } := by rw [← unfit]
    rw [stays] at dropped
    rw [stays, staysP]
    obtain ⟨midP, droppedP, scan⟩ := udp_drop_unfit_cleared laws emptied sound dropped
    simp only [droppedP, Std.bind_ok]
    cases scan with
    | idle stays staysP =>
      subst stays staysP
      obtain ⟨lastP, failedP, scan⟩ := udp_queue_failed_cleared laws emptied sound failed
      exact ⟨lastP, by rw [failedP, Std.bind_ok], scan⟩
    | took i full reports other after =>
      have keep : ∀ v : UdpState, v.send_error ≠ none → Udp.queue_failed_v6 mem v = ok v := by
        intro v some_
        unfold Udp.queue_failed_v6
        cases e : v.send_error with
        | none => exact (some_ e).elim
        | some _ => simp [core.option.Option.is_some]
      obtain rfl := Library.ok_inj ((keep mid full).symm.trans failed)
      exact ⟨midP, by rw [keep midP (by rw [reports.1]; exact full), Std.bind_ok], .took i full reports other after⟩
  · simp only [unfit, ↓reduceIte] at pull ⊢
    obtain ⟨last, failed, pull⟩ := Library.bind_ok_inv pull
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj pull
    obtain ⟨lastP, failedP, scan⟩ := udp_queue_failed_cleared laws emptied sound failed
    refine ⟨lastP, ?_, scan⟩
    rw [show Udp.queue_failed_v6 mem _ = _ from failedP, Std.bind_ok]

#print axioms udp_drop_unfit_cleared
#print axioms udp_queue_failed_cleared
#print axioms udp_set_sizes_cleared
#print axioms udp_pull_owed_cleared

end StackGlue.Poll
