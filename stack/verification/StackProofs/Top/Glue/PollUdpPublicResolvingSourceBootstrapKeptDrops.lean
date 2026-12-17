import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressCheck
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupScan

/-! # Datagrams that leave because they do not fit or their lookup failed

A size change, a failed lookup and the pull of an owed report each take at most one
first datagram a scan, from any row, whoever queued it. `bootstrapUdpGone rows` are the
records after the first datagrams of `rows` left, in that order. A datagram from 0.0.0.0
leaves here only because it does not fit: it never has a lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Answer" => layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
  fictionet_interface_datagrams.IcmpMessage)
variable {mem : memory.Memory UM U P Rows Addr} {n : Usize} {u u' : Udp UM U P Rows Addr} {entries : List BootstrapUdpTracked}

def bootstrapUdpGone (rows : List Usize) (entries : List BootstrapUdpTracked) : List BootstrapUdpTracked :=
  rows.foldl (fun es i => bootstrapUdpPopped i es) entries

private theorem popped_none {i : Usize} {entries : List BootstrapUdpTracked} (none_ : ∀ t ∈ entries, t.occ.slot ≠ i) :
    bootstrapUdpPopped i entries = entries := by
  unfold bootstrapUdpPopped
  conv_rhs => rw [← List.filterMap_some (l := entries)]
  exact List.filterMap_congr fun t here => by simp [none_ t here]

/-- `refuse` on any row: with a datagram queued it takes the first, with none it takes
nothing. -/
theorem bootstrapUdp_refuse (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {i : Usize} (run : Udp.refuse mem u i = ok u') :
    BootstrapUdpTable mem n u' (bootstrapUdpPopped i entries) ∧ UdpTxPlain mem u' := by
  have laws := storage.rows
  obtain ⟨o, back, read, access⟩ := laws.1 u.rows i
  cases o with
  | none =>
    unfold Udp.refuse at run
    rw [access, Std.bind_ok] at run
    obtain rfl := Library.ok_inj run
    rw [popped_none fun t here slot => by
      obtain ⟨_, r⟩ := table.present t here
      rw [slot] at r; cases Library.ok_inj (r.symm.trans read)]
    exact bootstrapUdp_same laws table plain (laws.2.2.2 _ _ _ access) rfl
  | some row =>
    obtain ⟨es, met, pay, view⟩ := table.views i row read
    cases es with
    | nil =>
      have empty : row.tx.len = 0#usize := UScalar.eq_of_val_eq (by simpa using view.len)
      unfold Udp.refuse at run
      rw [access, Std.bind_ok] at run
      simp only at run
      obtain ⟨q, pop, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have same_ : q = row.tx := by
        unfold Queue.pop at pop
        simp only [empty] at pop
        exact (Library.ok_inj pop).symm
      subst same_
      rw [popped_none fun t here slot => by
        obtain ⟨_, at_, _⟩ := table.tracked t here row _ met pay (by rw [slot]; exact read) view
        simp at at_]
      exact bootstrapUdp_row_settled laws table plain access
        ⟨⟨rfl, rfl, rfl, rfl⟩, id, fun es met pay v => ⟨es, met, v, udpMetas_settled_refl es⟩⟩ fun no => (no rfl).elim
    | cons m rest =>
      obtain ⟨tx', taken⟩ := refuse_takes_head (udpRowsOkOfLawful laws) read view run
      exact bootstrapUdp_left table plain (new := { row with tx := tx', wait_v6 := .None }) taken.count read taken.rowAt
        taken.rowOther (by rw [taken.frame]) ⟨rfl, rfl, rfl, rfl⟩ (table.checks i row read) rfl view taken.view
        (udpMetas_settled_refl rest)

/-- One look at the size limits. What it took is owed as a report of no row. -/
theorem bootstrapUdp_drop_unfit (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) (run : Udp.drop_unfit mem u = ok u') :
    ∃ gone : List Usize, BootstrapUdpTable mem n u' (bootstrapUdpGone gone entries) ∧ UdpTxPlain mem u' ∧
      ((gone = [] ∧ u' = u) ∨ ∃ i limit, gone = [i] ∧ u'.send_error = some (.TooLarge limit) ∧
        u'.send_error_at = UNFIT) := by
  rcases udp_drop_unfit_case mem run with rfl | ⟨i, dropped, limit, refuse, rfl⟩
  · exact ⟨[], table, plain, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨table', plain'⟩ := bootstrapUdp_refuse storage table plain refuse
    obtain ⟨table₂, plain₂⟩ := bootstrapUdp_same storage.rows table' plain'
      (u' := { dropped with send_error := some (.TooLarge limit), send_error_at := UNFIT }) rfl rfl
    exact ⟨[i], table₂, plain₂, .inr ⟨i, limit, rfl, rfl, rfl⟩⟩

/-- New limits. While a report is owed no row is looked at. -/
theorem bootstrapUdp_set_sizes (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {size4 size6 : Usize} (run : Udp.set_sizes mem u size4 size6 = ok u') :
    ∃ gone : List Usize, gone.length ≤ 1 ∧ BootstrapUdpTable mem n u' (bootstrapUdpGone gone entries) ∧
      UdpTxPlain mem u' ∧ (u.send_error ≠ none → gone = []) := by
  unfold Udp.set_sizes at run
  obtain ⟨table₁, plain₁⟩ := bootstrapUdp_same storage.rows table plain
    (u' := { u with size4_max := size4, size6_max := size6 }) rfl rfl
  cases owed : u.send_error with
  | none =>
    simp only [owed, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
    rw [← owed] at run
    obtain ⟨gone, table', plain', case_⟩ := bootstrapUdp_drop_unfit storage table₁ plain₁ run
    exact ⟨gone, by rcases case_ with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp, table', plain', fun no => (no rfl).elim⟩
  | some _ =>
    simp only [owed, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at run
    rw [← owed] at run
    obtain rfl := Library.ok_inj run
    exact ⟨[], by simp, table₁, plain₁, fun _ => rfl⟩

/-- One look for a first datagram whose lookup failed. It is never a record. -/
theorem bootstrapUdp_queue_failed (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) (run : Udp.queue_failed_v6 mem u = ok u') :
    ∃ gone : List Usize, gone.length ≤ 1 ∧ BootstrapUdpTable mem n u' (bootstrapUdpGone gone entries) ∧
      UdpTxPlain mem u' ∧ ∀ i ∈ gone, ∀ t ∈ entries, t.occ.slot = i → t.pos ≠ 0 := by
  cases (queue_failed_resolution_readback mem u u' n table.count run).1 with
  | unchanged => exact ⟨[], by simp, table, plain, fun _ no => nomatch no⟩
  | @queued i row popped _ read failed _ refuse =>
    obtain ⟨table', plain'⟩ := bootstrapUdp_refuse storage table plain refuse
    obtain ⟨table₂, plain₂⟩ := bootstrapUdp_same storage.rows table' plain'
      (u' := { popped with send_error := some .AddressUnreachable6, send_error_at := i }) rfl rfl
    refine ⟨[i], by simp, table₂, plain₂, fun j here t there slot pos => ?_⟩
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨es, met, pay, view⟩ := table.views j row read
    obtain ⟨m, at_, entry⟩ := table.tracked t there row es met pay (by rw [slot]; exact read) view
    obtain ⟨m', o, at', v6⟩ := plain.waits j row es met pay read view (by rw [failed]; simp)
    rw [pos, at'] at at_
    obtain rfl := Option.some.inj at_
    rw [entry.remoteEq] at v6; cases v6

/-- A lookup failed: every row that waits for it is marked, then one look is taken. -/
theorem bootstrapUdp_failed_v6 (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {now token : U64}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem u now token = ok u') :
    ∃ gone : List Usize, gone.length ≤ 1 ∧ BootstrapUdpTable mem n u' (bootstrapUdpGone gone entries) ∧
      UdpTxPlain mem u' ∧ ∀ i ∈ gone, ∀ t ∈ entries, t.occ.slot = i → t.pos ≠ 0 := by
  obtain ⟨after, marks, look⟩ := udp_failed_v6_marks (now := now) (udpRowsOkOfLawful storage.rows) table.count run
  have kept : UdpRowsSettled mem u.rows after := by
    refine ⟨marks.count, fun i h => ?_, fun i old h => ?_⟩
    · exact (marks.row i).trans (by erw [h, Std.bind_ok]; rfl)
    · exact ⟨markResolutionFailed token old, (marks.row i).trans (by erw [h, Std.bind_ok]; rfl), ⟨rfl, rfl, rfl, rfl⟩, id,
        fun es met pay v => ⟨es, met, v, udpMetas_settled_refl es⟩⟩
  have table₁ := table.settled (u' := { u with rows := after }) storage.rows kept rfl
  have plain₁ := plain.settled (u' := { u with rows := after }) storage.rows table.views kept rfl
    fun i old new was now some_ => by
      have marked := (marks.row i).symm.trans now
      erw [was, Std.bind_ok] at marked
      rw [Option.map_some] at marked
      obtain rfl := Option.some.inj (Library.ok_inj marked)
      refine .inl fun none_ => some_ ?_
      unfold markResolutionFailed
      rw [none_]
  exact bootstrapUdp_queue_failed storage table₁ plain₁ look

theorem bootstrapUdp_unblocked (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem u = ok u') :
    BootstrapUdpTable mem n u' entries ∧ UdpTxPlain mem u' := by
  obtain ⟨ran, _⟩ := udp_unblocked_of_run (udpRowsOkOfLawful storage.rows) table.count run
  have kept : UdpRowsSettled mem u.rows u'.rows := by
    refine ⟨ran.count, fun i h => ?_, fun i old h => ?_⟩
    · exact (ran.row i).trans (by erw [h, Std.bind_ok]; rfl)
    · exact ⟨{ old with deferred := if u.deferred_at = core.num.U64.MAX then old.deferred else false },
        (ran.row i).trans (by erw [h, Std.bind_ok]; rfl), ⟨rfl, rfl, rfl, rfl⟩, id,
        fun es met pay v => ⟨es, met, v, udpMetas_settled_refl es⟩⟩
  refine ⟨table.settled storage.rows kept (by rw [ran.fields]),
    plain.settled storage.rows table.views kept (by rw [ran.fields]) fun i old new was now some_ => ?_⟩
  have marked := (ran.row i).symm.trans now
  erw [was, Std.bind_ok] at marked
  rw [Option.map_some] at marked
  obtain rfl := Option.some.inj (Library.ok_inj marked)
  exact .inl some_

/-- The pull that hands up an owed report. The same call may take one more datagram,
whose report is then owed in its place. -/
theorem bootstrapUdp_pull_owed (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {why : fictionet_interface_datagrams.SendRefusal} (owed : u.send_error = some why)
    {now : U64} {p : Answer} (run : udpPull mem u now = ok (p, u')) :
    p = (if u.send_error_at = UNFIT then .Up (.Sent (.Refused .DoesNotFit))
        else .Up (.IpResult (some u.send_error_at) (.Refused why))) ∧
      ∃ gone : List Usize, gone.length ≤ 1 ∧ BootstrapUdpTable mem n u' (bootstrapUdpGone gone entries) ∧
        UdpTxPlain mem u' ∧
        (u.send_error_at ≠ UNFIT → ∀ i ∈ gone, ∀ t ∈ entries, t.occ.slot = i → t.pos ≠ 0) := by
  obtain ⟨table₁, plain₁⟩ := bootstrapUdp_same storage.rows table plain (u' := { u with send_error := none }) rfl rfl
  by_cases unfit : u.send_error_at = UNFIT
  · obtain ⟨rfl, mid, drop, _, failed, full⟩ := pull_unfit_exact mem owed unfit table.count run
    refine ⟨by rw [ite_eq_left unfit], ?_⟩
    obtain ⟨gone, table₂, plain₂, case_⟩ := bootstrapUdp_drop_unfit storage table₁ plain₁ drop
    rcases case_ with ⟨rfl, rfl⟩ | ⟨i, limit, rfl, error, _⟩
    · obtain ⟨gone, short, table', plain', _⟩ := bootstrapUdp_queue_failed storage table₂ plain₂ failed
      exact ⟨gone, short, table', plain', fun no => (no unfit).elim⟩
    · obtain rfl := full (by rw [error]; simp)
      exact ⟨[i], by simp, table₂, plain₂, fun no => (no unfit).elim⟩
  · have ran := (pull_ip_refusal_effect mem u now owed unfit).symm.trans run
    obtain ⟨_, failed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    obtain ⟨gone, short, table', plain', never⟩ := bootstrapUdp_queue_failed storage table₁ plain₁ failed
    exact ⟨by rw [ite_eq_right unfit], gone, short, table', plain', fun _ => never⟩

end StackGlue.Poll
