import StackProofs.Top.Glue.PollUdpRetainedSourceRefresh
import StackProofs.Top.Glue.PollUdpRetainedMixedProvenance
import StackProofs.Top.Glue.PollEntryUdpSizeNative

/-! Post-`unblocked` lift of `RetainedRefreshPreservation` onto `ss'.udp.udp`,
`TableAcceptedTags` preservation across `Udp.refuse`, `Udp.set_sizes` and a pull that
hands up an owed refusal, and repeated `Udp.check_sources`
recheck directly on an existing `RetainedCheckSourcesReceipt` via
`UdpQueue.check_sources_loop_spec` (supporting repeated drift, withdrawal to
`SourceCheck.Withdrawn`, and an address returning to `SourceCheck.Held`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section RefreshAfterUnblockedAndRecheck

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
private abbrev uRowsMix (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Combined view and accepted-origin tag discipline across every populated row
`j < n`, preserved verbatim across `Udp.refuse`, `Udp.set_sizes`,
`Udp.queue_failed_v6`, and a pull that hands up an owed refusal. -/
def TableAcceptedViews (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u : UdpState) : Prop :=
  (uRowsMix mem).count u.rows = ok n ∧
  ∀ j sock, j.val < n.val → (uRowsMix mem).row u.rows j = ok (some sock) →
    ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay ∧
      ∀ m ∈ es, MetaAcceptedTag m

theorem TableAcceptedViews.after_refuse {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem)) {n at_ : Usize} {u u' : UdpState}
    (h : TableAcceptedViews mem n u)
    (hRef : Udp.refuse mem u at_ = ok u') :
    TableAcceptedViews mem n u' := by
  unfold Udp.refuse at hRef
  obtain ⟨⟨o, back⟩, hrm, hRef⟩ := Library.bind_ok_inv hRef
  obtain ⟨_, _, hread, hmut⟩ := hRows.law.agree u.rows at_
  cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
  cases o with
  | none =>
    cases Library.ok_inj hRef
    refine ⟨by rw [hRows.none_back u.rows at_ back hrm]; exact h.1, fun j sock hj hR => ?_⟩
    rw [hRows.none_back u.rows at_ back hrm] at hR
    exact h.2 j sock hj hR
  | some sock =>
    obtain ⟨q', hpop, hRef⟩ := Library.bind_ok_inv hRef
    cases Library.ok_inj hRef
    have hwrit := hRows.law.write u.rows at_ sock back hrm { sock with tx := q', wait_v6 := .None }
    refine ⟨hwrit.count.trans h.1, fun j sock' hj hRow' => ?_⟩
    rw [hwrit.rows j] at hRow'
    by_cases hEq : j = at_
    · subst hEq
      simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hRow'; subst sock'
      obtain ⟨es0, met0, pay0, hV0, hTag0⟩ := h.2 j sock hj hread
      cases es0 with
      | nil =>
        have hLen0 : sock.tx.len = 0#usize := UScalar.eq_of_val_eq (by simpa using hV0.len)
        unfold Queue.pop at hpop
        simp [hLen0] at hpop
        subst q'
        exact ⟨[], met0, pay0, hV0, hTag0⟩
      | cons hd tl =>
        obtain ⟨qPop, hPopV, hVTl⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst hV0
        obtain rfl := Library.ok_inj (hPopV.symm.trans hpop)
        exact ⟨tl, met0, pay0, hVTl, fun m hm => hTag0 m (List.mem_cons_of_mem _ hm)⟩
    · rw [ite_eq_right hEq] at hRow'
      exact h.2 j sock' hj hRow'

/-- New sizes write no row. -/
theorem TableAcceptedViews.after_set_sizes {mem : memory.Memory UM U P Rows Addr}
    {n z4 z6 : Usize} {u u' : UdpState}
    (h : TableAcceptedViews mem n u)
    (hSet : Udp.set_sizes mem u z4 z6 = ok u') :
    TableAcceptedViews mem n u' := by
  cases Library.ok_inj (hSet.symm.trans (udp_set_sizes_run mem u z4 z6))
  exact h

theorem TableAcceptedViews.after_queue_failed_v6 {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem)) {n : Usize} {u u' : UdpState}
    (h : TableAcceptedViews mem n u)
    (hQf : Udp.queue_failed_v6 mem u = ok u') :
    TableAcceptedViews mem n u' := by
  unfold Udp.queue_failed_v6 at hQf
  cases hse : u.send_error with
  | some _ =>
    simp only [hse, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, ok.injEq] at hQf
    rw [← hQf]; exact h
  | none =>
    simp only [hse, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      h.1, bind_ok] at hQf
    obtain ⟨res, hloop, hok⟩ := Library.bind_ok_inv hQf
    cases Library.ok_inj hok
    let mkU (r : Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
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
    have hLoop : ∀ at_ res,
        Udp.queue_failed_v6_loop mem u.rows u.turn u.chosen u.source4 u.source6 u.addresses
          u.size4_max u.size6_max none u.send_error_at u.ephemeral_key
          u.ephemeral_binds u.deferred_at u.bootstrap u.too_big u.config n at_ = ok res →
        TableAcceptedViews mem n (mkU res) := by
      apply Udp.queue_failed_v6_loop.fixpoint_induct mem u.rows u.turn u.chosen u.source4 u.source6
        u.addresses u.size4_max u.size6_max none u.send_error_at u.ephemeral_key
        u.ephemeral_binds u.deferred_at u.bootstrap u.too_big u.config n
        (motive := fun loop => ∀ at_ res, loop at_ = ok res → TableAcceptedViews mem n (mkU res))
      · exact Loop.answers_admissible1 _
      · intro loop ih at_ res hstep
        dsimp only at hstep; split at hstep
        · obtain ⟨o2, _, hstep⟩ := Library.bind_ok_inv hstep
          cases o2 with
          | none => obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih _ _ hstep
          | some s =>
            obtain ⟨b, _, hstep⟩ := Library.bind_ok_inv hstep
            split at hstep
            · split at hstep
              · obtain ⟨uRef, hRef, hstep⟩ := Library.bind_ok_inv hstep
                cases Library.ok_inj hstep
                have hAfter : TableAcceptedViews mem n uRef :=
                  TableAcceptedViews.after_refuse hRows (u := { u with send_error := none }) h hRef
                exact hAfter
              · obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih _ _ hstep
            · obtain ⟨_, _, hstep⟩ := Library.bind_ok_inv hstep; exact ih _ _ hstep
        · cases Library.ok_inj hstep; exact h
    exact hLoop 0#usize res hloop

/-- The pull that hands up an owed refusal keeps every queue's tags: only an IPv6 datagram
whose resolution failed leaves its queue. -/
theorem TableAcceptedViews.after_owed_pull {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem)) {n : Usize} {now : U64} {u u' : UdpState} {why : Nr}
    {p : layer.Pulled Ab}
    (h : TableAcceptedViews mem n u) (owed : u.send_error = some why)
    (hPull : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem u now = ok (p, u')) :
    TableAcceptedViews mem n u' := by
  have run := (pull_ip_refusal_effect mem u now owed).symm.trans hPull
  obtain ⟨uPost, hQf, hok⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj hok
  exact TableAcceptedViews.after_queue_failed_v6 hRows (u := { u with send_error := none }) h hQf

/-- So do the pulls until no SEND error is owed. -/
theorem TableAcceptedViews.after_send_error_drain {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsMix mem)) {n : Usize} {now : U64} {u u' : UdpState}
    (h : TableAcceptedViews mem n u) (hDrain : UdpSendErrorDrain mem now u u') :
    TableAcceptedViews mem n u' := by
  induction hDrain with
  | done _ => exact h
  | step owed pull _ ih => exact ih (h.after_owed_pull hRows owed pull)

end RefreshAfterUnblockedAndRecheck

end StackGlue.Poll
