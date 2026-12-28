import UdpLayer.Top.CheckSources
import UdpLayer.Top.NextJudged
import UdpLayer.Top.PullSettles
import UdpLayer.Top.RowsOk

/-! # One pull of UDP, from any table that reads back

From any table that reads back (`TableReads`) `pull` returns, keeps the table readable and does not
raise `pullWork`; it lowers `pullWork`, or answers `Nothing` and keeps `turn` (`udp_pull_work`). A
quiet pull leaves UDP settled, and `check_sources` keeps the table readable. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp Machines.Storage
open UdpLayerSim UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type}

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

/-- What UDP has left to pull at `now`: queued datagrams, a pending send error, and the datagrams
that do not wait. -/
noncomputable def pullWork (mem : memory.Memory X M P R AD) (n : Usize) (now : U64) (s : Udp X M P R AD) : Nat :=
  2 * burst mem n s + errs s + free mem n now s

variable {mem : memory.Memory X M P R AD} {n : Usize} {now : U64} {s s' : Udp X M P R AD}

/-- One datagram fewer lowers the work, whatever is owed. -/
theorem pullWork_lt (queued : burst mem n s' < burst mem n s) (ready : free mem n now s' ≤ free mem n now s) :
    pullWork mem n now s' < pullWork mem n now s := by
  have := errs_le s'
  unfold pullWork
  omega

theorem pullWork_le (queued : burst mem n s' ≤ burst mem n s) (owed : s'.send_error = s.send_error)
    (ready : free mem n now s' ≤ free mem n now s) : pullWork mem n now s' ≤ pullWork mem n now s := by
  have : errs s' = errs s := by unfold errs; rw [owed]
  unfold pullWork
  omega

private theorem held_returns {u : Udp X M P R AD} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst u.addresses a) (m : Meta) :
    ∃ b, Udp.held_source mem u m = ok b := by
  obtain ⟨b, fit, _⟩ := fits_family_ok m.remote m.len u.size4_max u.size6_max
  unfold Udp.held_source
  rw [same_family_eq, Std.bind_ok, UdpEffect.check_eq reads, Std.bind_ok, fit]
  cases UdpEffect.checkOf u.source4 u.source6 a m.local <;> simp

/-- One pull of UDP returns, keeps the table readable, and never raises `pullWork`; it lowers
`pullWork`, or answers `Nothing` and keeps `turn`. -/
theorem udp_pull_work
    (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (table : TableReads mem n s) (now : U64) :
    ∃ p next, (UdpTakes mem).pull s now = ok (p, next) ∧ TableReads mem n next ∧
      pullWork mem n now next ≤ pullWork mem n now s ∧
      (pullWork mem n now next < pullWork mem n now s ∨ p = .Nothing ∧ next.turn = s.turn) := by
  have laws := rows_ok rows
  have metas : Lawful _ _ := .of_chain metas
  have payload : Lawful _ _ := .of_chain payload
  cases owed : s.send_error with
  | some why =>
    obtain ⟨next, fails, drains, time, fewer⟩ := queue_failed_step laws metas payload (s := { s with send_error := none })
      ⟨table.count, table.views, table.addresses, table.bootstrap⟩
    have run := (pull_ip_refusal_effect mem s now owed).trans (by rw [fails, Std.bind_ok])
    have less : pullWork mem n now next < pullWork mem n now s := by
      rcases fewer with rfl | fewer
      · have one : errs s = 1 := by unfold errs; rw [owed]
        change 2 * burst mem n s + 0 + free mem n now s < 2 * burst mem n s + errs s + free mem n now s
        omega
      · exact pullWork_lt fewer (drains.free_le (.inl time))
    exact ⟨_, next, run, drains.reads ⟨table.count, table.views, table.addresses, table.bootstrap⟩, less.le, .inl less⟩
  | none =>
    obtain ⟨s1, turn, next⟩ := next_turn_returns laws table now
    have turned := table.turned laws next
    have work1 : pullWork mem n now s1 ≤ pullWork mem n now s :=
      pullWork_le turned.burst_le turned.send_error turned.free_le
    cases turn with
    | none => exact ⟨.Nothing, s1, pull_of_pulls mem (.idle owed next), turned.table, work1, .inr ⟨rfl, turned.same_turn⟩⟩
    | some i =>
      have inside := (turned.next i rfl).below
      obtain ⟨m, unspecified, can, first, unspecified_, canGo, _⟩ := next_judged laws turned.table (turned.next i rfl)
      have copied := (first_copy_ok mem _ _ _).mpr first
      cases can with
      | true =>
        exact ⟨.Nothing, s1, pull_of_pulls mem (.ready owed next first canGo), turned.table, work1, .inr ⟨rfl, turned.same_turn⟩⟩
      | false =>
        have ends (held notLocal : Bool) (verdict : Verdict mem s1 i m held notLocal) :
            ∃ p next, (UdpTakes mem).pull s now = ok (p, next) ∧ TableReads mem n next ∧
              pullWork mem n now next ≤ pullWork mem n now s ∧
              (pullWork mem n now next < pullWork mem n now s ∨ p = .Nothing ∧ next.turn = s.turn) := by
          cases held with
          | true =>
            obtain ⟨t, again, drains⟩ := rechecked_step laws metas turned.table inside
            exact ⟨.Nothing, _, pull_of_pulls mem (.judged owed next first canGo (.checked verdict .kept again)),
              drains.reads turned.table, (pullWork_le drains.burst_le rfl (drains.free_le (.inl rfl))).trans work1,
              .inr ⟨rfl, turned.same_turn⟩⟩
          | false =>
            obtain ⟨rows', refused, dropped, fewer⟩ := refuse_step laws metas payload turned.table (turned.next i rfl)
            obtain ⟨t, again, drains⟩ := rechecked_step laws metas (dropped.reads turned.table) inside
            have less := (pullWork_lt (now := now) (drains.burst_le.trans_lt fewer)
              ((drains.free_le (.inl rfl)).trans (dropped.free_le (.inl rfl)))).trans_le work1
            exact ⟨_, _, pull_of_pulls mem (.judged owed next first canGo (.checked verdict (.dropped refused) again)),
              drains.reads (dropped.reads turned.table), less.le, .inl less⟩
        obtain ⟨fits, fit, _⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
        cases unspecified with
        | true => exact ends _ _ (.unspecified copied unspecified_ fit)
        | false =>
          obtain ⟨a, addresses⟩ := turned.table.addresses
          obtain ⟨held, isHeld⟩ := held_returns addresses m
          exact ends _ _ (.specified copied unspecified_ isHeld fit)

/-- A pull that answers `Nothing` leaves UDP settled. -/
theorem udp_pull_quiet_settles
    (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {next : Udp X M P R AD} (table : TableReads mem n s)
    (run : (UdpTakes mem).pull s now = ok (.Nothing, next)) (firsts : FirstsOutbound mem next) :
    UdpSettled mem now next :=
  udp_pull_settles metas rows table.addresses (fun _ _ _ turn row =>
    have turned := table.turned (rows_ok rows) turn
    turned.table.views _ _ (turned.next _ rfl).below row) run firsts

/-- `check_sources` returns from any readable table and keeps it readable. -/
theorem udp_check_sources_reads
    (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {n : Usize} {s : Udp X M P R AD} (table : TableReads mem n s) :
    ∃ next, Udp.check_sources mem s = ok next ∧ TableReads mem n next := by
  have laws := rows_ok rows
  obtain ⟨a, reads⟩ := table.addresses
  obtain ⟨outRows, run, checked⟩ := udp_check_sources (.of_chain metas) laws table.count reads table.views
  refine ⟨_, run, checked.count, fun i sock' lt read => ?_, table.addresses, table.bootstrap⟩
  obtain ⟨old, _, acc⟩ := laws.law.agree s.rows i
  cases old with
  | none => cases Library.ok_inj ((checked.empty i (by simp) lt acc.row).symm.trans read)
  | some sock =>
    obtain ⟨es, met, pay, view⟩ := table.views i sock lt acc.row
    obtain ⟨new, es', met', read', out⟩ := checked.row i sock es met pay (by simp) lt acc.row view
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
    exact ⟨es', met', pay, out.view⟩

#print axioms udp_pull_work
#print axioms udp_pull_quiet_settles
#print axioms udp_check_sources_reads

end UdpLayerTop
