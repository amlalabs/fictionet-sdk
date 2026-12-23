import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietSelect
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedNative
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckRow
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState

/-! # The native UDP calls of a poll return

They read the table alone: the rows, a FIFO view of each send queue, the address list
and the bootstrap mode. What is queued, and for whom, does not matter. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem => Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev rowsRt (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What the calls below read of a table. -/
structure UdpTableReads (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u : UdpState) : Prop where
  count : (rowsRt mem).count u.rows = ok n
  views : ∀ i sock, i.val < n.val → (rowsRt mem).row u.rows i = ok (some sock) → ∃ es met pay,
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay
  addresses : ∃ a, UdpEffect.ReadsAs mem.AddressListInst u.addresses a
  bootstrap : ∃ b, mem.BOOTSTRAP = ok b ∧ u.bootstrap.mode = b

theorem PublicSourceBody.reads {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) : UdpTableReads mem n s where
  count := b.count
  views i sock inside read := let ⟨es, met, pay, tx⟩ := (b.fifo i sock inside read).tx; ⟨es, met, pay, tx.view⟩
  addresses := ⟨_, b.config.addresses⟩
  bootstrap := ⟨_, b.boot.mode, b.bootstrapMode⟩

theorem udp_unblocked_returns {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsRt mem)) {n : Usize}
    {u : UdpState} (count : (rowsRt mem).count u.rows = ok n) : ∃ u', (UdpLayer mem).unblocked u = ok u' := by
  change ∃ u', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem u = ok u'
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  split
  · obtain ⟨after, cleared⟩ := clear_deferred_loop_spec mem rows n n.val 0#usize u.rows (by simp) (by simp) count
    unfold Udp.clear_deferred
    simp only [count, cleared.loop, Std.bind_ok]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem udp_wake_returns {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsRt mem)) {n : Usize}
    {u : UdpState} (count : (rowsRt mem).count u.rows = ok n) : ∃ w, (UdpLayer mem).wake u = ok w := by
  have reads : ∀ i, ∃ o, (rowsRt mem).row u.rows i = ok o := fun i =>
    let ⟨o, _, acc⟩ := rows.law.agree u.rows i; ⟨o, acc.row⟩
  change ∃ w, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem u = ok w
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
  split
  · obtain ⟨w, out⟩ := wake_deferred_loop_spec mem u.rows n reads n.val 0#usize false (by simp) (by simp)
    unfold Udp.wake_deferred
    simp only [count, Std.bind_ok]
    exact ⟨w, out.loop⟩
  · rename_i idle
    obtain ⟨s1, r, select⟩ := udp_select_run rows count 0#u64
    have never : u.deferred_at = core.num.U64.MAX := by
      by_contra ne; exact idle (bne_iff_ne.mpr ne)
    have run := select.run
    rw [ite_eq_left never] at run
    obtain ⟨r', sender, rest⟩ := Library.bind_ok_inv run
    rw [sender, Std.bind_ok]
    cases r' <;> exact ⟨_, rfl⟩

/-- The first entry of a populated row with a queue can be taken off. -/
private theorem refuse_returns {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsRt mem)) {n i : Usize}
    {u : UdpState} (table : UdpTableReads mem n u) {sock : Socket U P} (inside : i.val < n.val)
    (read : (rowsRt mem).row u.rows i = ok (some sock)) (queued : sock.tx.len ≠ 0#usize) :
    ∃ u', Udp.refuse mem u i = ok u' ∧ u' = { u with rows := u'.rows } ∧ ∃ sock' es met pay,
      (rowsRt mem).row u'.rows i = ok (some sock') ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock'.tx es met
        pay := by
  obtain ⟨o, back, acc⟩ := rows.law.agree u.rows i
  obtain rfl := Library.ok_inj (acc.row.symm.trans read)
  obtain ⟨es, met, pay, view⟩ := table.views i sock inside read
  cases es with
  | nil => exact (queued (UScalar.eq_of_val_eq (by simpa using view.len))).elim
  | cons m rest =>
    obtain ⟨tx', pop, view'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
    refine ⟨_, refuse_spec mem u i sock back acc.row_mut tx' pop, rfl,
      { sock with tx := tx', wait_v6 := .None }, _, _, _, ?_, view'⟩
    exact ((rows.law.write u.rows i sock back acc.row_mut _).rows i).trans (ite_eq_left rfl)

theorem udp_queue_failed_returns {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsRt mem)) {n : Usize}
    {u : UdpState} (table : UdpTableReads mem n u) : ∃ u', Udp.queue_failed_v6 mem u = ok u' := by
  have loop : ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      ∃ out, Udp.queue_failed_v6_loop mem u.rows u.turn u.chosen u.source4 u.source6 u.addresses u.size4_max
        u.size6_max u.send_error u.send_error_at u.ephemeral_key u.ephemeral_binds u.deferred_at u.bootstrap
        u.too_big u.config n at_ = ok out := by
    intro k
    induction k with
    | zero =>
      intro at_ left le
      have stop : ¬ at_ < n := by scalar_tac
      exact ⟨_, by rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_right stop]⟩
    | succ k ih =>
      intro at_ left le
      have more : at_ < n := by scalar_tac
      obtain ⟨at1, added, value⟩ := usize_succ at_ n (by scalar_tac)
      obtain ⟨out, rest⟩ := ih at1 (by omega) (by omega)
      obtain ⟨o, _, acc⟩ := rows.law.agree u.rows at_
      rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_left more, acc.row, Std.bind_ok]
      cases o with
      | none => exact ⟨out, by simp only [added, Std.bind_ok, rest]⟩
      | some sock =>
        by_cases queued : sock.tx.len = 0#usize
        · cases wait : sock.wait_v6 <;>
            exact ⟨out, by simp [wait, queued, added, rest]⟩
        · obtain ⟨next, refused, _⟩ := refuse_returns rows table (by scalar_tac) acc.row queued
          cases wait : sock.wait_v6 with
          | Failed => exact ⟨_, by simp [wait, queued, refused]; rfl⟩
          | _ => exact ⟨out, by simp [wait, added, rest]⟩
  unfold Udp.queue_failed_v6
  cases owed : u.send_error with
  | some _ => exact ⟨u, by simp [core.option.Option.is_some]⟩
  | none =>
    obtain ⟨out, run⟩ := loop n.val 0#usize (by simp) (by simp)
    rw [owed] at run
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, table.count,
      Std.bind_ok, run]
    exact ⟨_, rfl⟩

theorem udp_failed_v6_returns {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsRt mem)) {n : Usize}
    {u : UdpState} (table : UdpTableReads mem n u) (now token : U64) :
    ∃ u', (UdpLayer mem).failed_v6 u now token = ok u' := by
  obtain ⟨after, read, count, run⟩ := failed_resolution_effect mem rows u now token n table.count
  have table' : UdpTableReads mem n { u with rows := after } := by
    refine ⟨count, fun i sock inside row => ?_, table.addresses, table.bootstrap⟩
    rw [read i inside] at row
    obtain ⟨o, old, row⟩ := Library.bind_ok_inv row
    cases o with
    | none => cases Library.ok_inj row
    | some sock₀ =>
      obtain rfl := Option.some.inj (Library.ok_inj row)
      obtain ⟨es, met, pay, view⟩ := table.views i sock₀ inside old
      refine ⟨es, met, pay, ?_⟩
      have same_ : (markResolutionFailed token sock₀).tx = sock₀.tx := by
        unfold markResolutionFailed; split <;> (try split) <;> rfl
      rw [same_]; exact view
  obtain ⟨u', returns⟩ := udp_queue_failed_returns rows table'
  exact ⟨u', run.trans returns⟩

private theorem awaits_returns (mem : memory.Memory UM U P Rows Addr) (u : UdpState) (m : Meta) :
    ∃ b, Udp.awaits_source mem u m = ok b := by
  obtain ⟨b, fit, _⟩ := fits_family_ok m.remote m.len u.size4_max u.size6_max
  unfold Udp.awaits_source
  rcases m.local with a | a <;> rcases remote : m.remote with r | r <;> rw [remote] at fit <;>
    simp [lift, fit]

private theorem held_returns {mem : memory.Memory UM U P Rows Addr} {u : UdpState} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst u.addresses a) (m : Meta) :
    ∃ b, Udp.held_source mem u m = ok b := by
  obtain ⟨b, fit, _⟩ := fits_family_ok m.remote m.len u.size4_max u.size6_max
  obtain ⟨family, _, same_, _⟩ := named_reads m
  unfold Udp.held_source
  rw [same_, Std.bind_ok, UdpEffect.check_eq reads, Std.bind_ok, fit]
  cases UdpEffect.checkOf u.source4 u.source6 a m.local <;> simp

/-- Native `pull` returns, from any table. -/
theorem udp_pull_returns {mem : memory.Memory UM U P Rows Addr}
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (rowsRt mem)) {n : Usize} {u : UdpState} (table : UdpTableReads mem n u)
    (fit : u.send_error = none ∨ u.send_error_at ≠ UNFIT) (now : U64) : ∃ p u', udpPull mem u now = ok (p, u') := by
  cases owed : u.send_error with
  | some why =>
    have run := pull_ip_refusal_effect mem u now owed (fit.resolve_left (by rw [owed]; simp))
    obtain ⟨u', failed⟩ := udp_queue_failed_returns (u := { u with send_error := none }) rows
      ⟨table.count, table.views, table.addresses, table.bootstrap⟩
    rw [failed, Std.bind_ok] at run
    exact ⟨_, _, run⟩
  | none =>
    obtain ⟨s1, r, select⟩ := udp_select_run rows table.count now
    have frame := select.frame
    unfold UdpPullFrame at frame
    cases r with
    | none => exact ⟨_, _, udp_pull_of_no_sender owed select⟩
    | some i =>
    obtain ⟨inside, sock, read, queued⟩ := select.chosen i rfl
    have table1 : UdpTableReads mem n s1 := by
      refine ⟨select.count, fun j sk lt row => ?_, by rw [frame]; exact table.addresses,
        by rw [frame]; exact table.bootstrap⟩
      obtain ⟨o, _, acc⟩ := rows.law.agree u.rows j
      cases o with
      | none => cases Library.ok_inj (((select.rows j lt).1 acc.row).symm.trans row)
      | some old =>
        obtain ⟨d, here⟩ := (select.rows j lt).2 old acc.row
        obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
        exact table.views j old lt acc.row
    obtain ⟨es, met, pay, view⟩ := table1.views i sock inside read
    cases es with
    | nil => exact (queued (UScalar.eq_of_val_eq (by simpa using view.len))).elim
    | cons m rest =>
    have front := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
    have first : Udp.first mem s1 i = ok (some m) := (first_effect mem _ _ _).mpr (.socket read front)
    have copied := (first_copy_ok mem _ _ _).mpr first
    obtain ⟨boot, mode, at_⟩ := table1.bootstrap
    have unspecified_ : unspecified_source mem m s1.bootstrap = ok (unspecOf m.entry && acquiringOf boot) := by
      rw [← UdpLayerMemory.with_boot mem mode]; exact unspecified_source_spec mem boot m s1.bootstrap at_
    obtain ⟨a, addresses⟩ := table1.addresses
    obtain ⟨fits, fit', _⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
    -- Every verdict on the head runs to its end.
    have unsendable : ∃ p u', Udp.unsendable mem s1 i now = ok (p, u') := by
      have ends : ∀ held notLocal, Verdict mem s1 i held false notLocal →
          ∃ p u', Udp.unsendable mem s1 i now = ok (p, u') := by
        intro held notLocal verdict
        have recheck : ∀ s2 : UdpState, s2 = { s1 with rows := s2.rows } → ∀ sk es met pay,
            (rowsRt mem).row s2.rows i = ok (some sk) →
            View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sk.tx es met
              pay → ∃ t, Rechecked mem s2 i t := by
          intro s2 same_ sk es met pay row view
          obtain ⟨o, back, acc⟩ := rows.law.agree s2.rows i
          obtain rfl := Library.ok_inj (acc.row.symm.trans row)
          obtain ⟨sk', _, _, out⟩ := check_source_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst metas sk view s2.source4 s2.source6
            s2.addresses a (by rw [same_]; exact addresses)
          exact ⟨_, .some acc.row_mut out.call⟩
        cases held with
        | true =>
          obtain ⟨t, again⟩ := recheck s1 rfl sock _ _ _ read view
          exact ⟨_, _, unsendable_of_run mem (.checked verdict .kept again)⟩
        | false =>
          obtain ⟨s2, refused, same_, sk, es, met, pay, row, view⟩ := refuse_returns rows table1 inside read queued
          obtain ⟨t, again⟩ := recheck s2 same_ sk es met pay row view
          exact ⟨_, _, unsendable_of_run mem (.checked verdict (.dropped refused) again)⟩
      cases which : unspecOf m.entry && acquiringOf boot with
      | true => exact ends _ _ (.unspecified copied (unspecified_.trans (by rw [which])) fit')
      | false =>
        obtain ⟨held, isHeld⟩ := held_returns addresses m
        obtain ⟨waits, isWaiting⟩ := awaits_returns mem s1 m
        have verdict := Verdict.specified copied (unspecified_.trans (by rw [which])) isHeld isWaiting fit'
        cases waits with
        | false => exact ends _ _ verdict
        | true =>
          obtain ⟨s', run, _⟩ := udp_deferred_chosen_run rows select.count inside read now
          exact ⟨_, _, unsendable_of_run mem (.deferred verdict run)⟩
    obtain ⟨p, u', last⟩ := unsendable
    have sendable : ∃ b, (if unspecOf m.entry && acquiringOf boot then Udp.sendable_unspecified mem s1 m
        else Udp.sendable mem s1 m) = ok b := by
      split
      · obtain ⟨b, run, _⟩ := sendable_unspecified_spec mem boot s1 at_ m n select.count fun j =>
          let ⟨o, _, acc⟩ := rows.law.agree s1.rows j; ⟨o, acc.row⟩
        rw [UdpLayerMemory.with_boot mem mode] at run
        exact ⟨b, run⟩
      · obtain ⟨b, run, _⟩ := sendable_spec mem s1 m; exact ⟨b, run⟩
    obtain ⟨b, run⟩ := sendable
    have check : udpHeadSendable mem s1 m = ok b := by
      unfold udpHeadSendable; rw [unspecified_, Std.bind_ok]; exact run
    have whole := udp_pull_of_head owed select first check
    cases b with
    | true => exact ⟨_, _, whole⟩
    | false => exact ⟨_, _, whole.trans last⟩

#print axioms udp_pull_returns
#print axioms udp_failed_v6_returns
#print axioms udp_wake_returns

end StackGlue.Poll
