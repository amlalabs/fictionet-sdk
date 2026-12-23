import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressCheck
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupScan

/-! # Datagrams that leave because their lookup failed

A failed lookup and the pull of an owed report each take at most one first datagram, from any
row, whoever queued it. `bootstrapUdpGone rows` are the records after the first datagrams of
`rows` left, in that order. A datagram from 0.0.0.0 never leaves here: it has no lookup. -/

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
    p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧
      ∃ gone : List Usize, gone.length ≤ 1 ∧ BootstrapUdpTable mem n u' (bootstrapUdpGone gone entries) ∧
        UdpTxPlain mem u' ∧ ∀ i ∈ gone, ∀ t ∈ entries, t.occ.slot = i → t.pos ≠ 0 := by
  obtain ⟨table₁, plain₁⟩ := bootstrapUdp_same storage.rows table plain (u' := { u with send_error := none }) rfl rfl
  have ran := (pull_ip_refusal_effect mem u now owed).symm.trans run
  obtain ⟨_, failed, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨rfl, bootstrapUdp_queue_failed storage table₁ plain₁ failed⟩

end StackGlue.Poll
