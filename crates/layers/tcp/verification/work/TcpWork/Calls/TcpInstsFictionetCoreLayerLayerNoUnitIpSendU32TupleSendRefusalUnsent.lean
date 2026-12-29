import TcpWork.Calls.TcpDeferred
import TcpWork.Calls.TcpTooLargeChosen
import TcpLayer.Effect.Tcp.ResolutionFailure
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_unsent

/-! # Work of the layer's `unsent`

The call and `Tcp.unsent_chosen`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent.work {M Buffer Runs Rows Owed : Type}
    (mem : memory.Memory M Buffer Runs Rows Owed)
    (law : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (self : Tcp M Buffer Runs Rows Owed) {F R O : Nat}
    (hF : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.flight.len.val ≤ F)
    (hR : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.sacked.len.val ≤ R)
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) (why : fictionet_interface_datagrams.SendRefusal) :
    Bounded (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem self now why)
      (9003 + Tcp.step_clock.cost + 6 * O + output.Conn.refused_after_sent.cost + icmp.Conn.limit_segment.cost +
        icmp.Conn.resolution_failed_v6.cost + 1 + 42 * F + 5 * R) := by
  have chosen := Tcp.unsent_chosen.work mem law self hF hR hO now
  have deferral := Tcp.deferred_chosen.work mem self hO now
  cases why <;> unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
  case AddressUnreachable6 =>
    unfold Counted.Bounded
    intro out cost result
    obtain ⟨_, firstCost, remainingCost, tick, rest, costEq⟩ :=
      Counted.run_bind_inv_explicit result
    have tickCost := Counted.Bounded.tick.run_le tick
    dsimp only at rest
    obtain ⟨⟨table, prepared, owed⟩, readCost, sendCost, read, sent, remainingEq⟩ :=
      Counted.run_bind_inv_explicit rest
    let next : Tcp M Buffer Runs Rows Owed :=
      { self with rows := table, prepared, reports_owed := owed }
    have useChosen (flight : ∀ i conn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i = ok (some conn) →
          conn.flight.len.val ≤ F) (sacked : ∀ i conn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i = ok (some conn) →
          conn.sacked.len.val ≤ R) :
        sendCost ≤ 9000 + Tcp.step_clock.cost + 6 * O +
          output.Conn.refused_after_sent.cost + 42 * F + 5 * R :=
      (Tcp.unsent_chosen.work mem law next flight sacked hO now).run_le sent
    split at read
    · obtain ⟨same, zero⟩ := Counted.run_pure_value_ok read
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, _, _⟩ := same
      have bound := useChosen hF hR
      omega
    · obtain ⟨same, zero⟩ := Counted.run_pure_value_ok read
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, _, _⟩ := same
      have bound := useChosen hF hR
      omega
    · rename_i i _
      obtain ⟨⟨slot, write⟩, slotCost, updateCost, accessed, updated, readEq⟩ :=
        Counted.run_bind_inv_explicit read
      have slotWork := (Counted.Bounded.storage _).run_le accessed
      have native := Counted.run_storage_ok accessed
      cases slot with
      | none =>
        dsimp only at updated
        obtain ⟨⟨_, _⟩, idleCost, writeCost, idle, written, updateEq⟩ :=
          Counted.run_bind_inv_explicit updated
        obtain ⟨sameIdle, zeroIdle⟩ := Counted.run_pure_value_ok idle
        obtain ⟨writeRows, markOwed⟩ := Prod.mk.inj sameIdle
        rw [writeRows, markOwed] at written
        obtain ⟨same, zeroWrite⟩ := Counted.run_pure_value_ok written
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, _, _⟩ := same
        have kept := law.2.2.2 self.rows i write native
        have bound := useChosen (by simpa only [kept] using hF) (by simpa only [kept] using hR)
        omega
      | some conn =>
        dsimp only at updated
        obtain ⟨⟨table', owed'⟩, reportCost, writeCost, reported, written, updateEq⟩ :=
          Counted.run_bind_inv_explicit updated
        obtain ⟨value, failureCost, frameCost, failure, framed, reportEq⟩ :=
          Counted.run_bind_inv_explicit reported
        have failureWork := (icmp.Conn.resolution_failed_v6.bounded _ _ _ _ conn).run_le failure
        have down := icmp.Conn.resolution_failed_v6.down
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst conn
        unfold Counted.Down at down
        have nativeFailure := down _ _ failure
        rw [TcpEffect.conn_resolution_failed_v6_eq mem] at nativeFailure
        obtain rfl := (Library.ok_inj nativeFailure).symm
        obtain ⟨sameFrame, zeroFrame⟩ := Counted.run_pure_value_ok framed
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameFrame
        obtain ⟨same, zeroWrite⟩ := Counted.run_pure_value_ok written
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, _, _⟩ := same
        have flight : (TcpEffect.failedResolutionRow conn).flight.len.val ≤ conn.flight.len.val := by
          cases report : conn.settings.reports <;> simp [TcpEffect.failedResolutionRow, report]
        have sacked : (TcpEffect.failedResolutionRow conn).sacked.len.val ≤ conn.sacked.len.val := by
          cases report : conn.settings.reports <;> simp [TcpEffect.failedResolutionRow, report]
        have bound := useChosen (rows_written_le law native _ (fun row => row.flight.len.val) hF flight)
          (rows_written_le law native _ (fun row => row.sacked.len.val) hR sacked)
        omega

  all_goals bound_done

end fictionet_layer_tcp.Counted
