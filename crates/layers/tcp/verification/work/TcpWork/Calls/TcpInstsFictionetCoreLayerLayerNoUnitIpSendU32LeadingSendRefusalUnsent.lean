import TcpWork.Calls.TcpDeferred
import TcpWork.Calls.TcpGrowSent
import TcpWork.Calls.TcpTooLargeChosen
import TcpWork.Keeps.ChosenPackets
import TcpLayer.Effect.Tcp.ResolutionFailure
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_unsent

/-! # Work of the layer's `unsent`

The call, the step by the refusal, and `Tcp.grow_sent` on a row that the step gave at most six groups
more. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent.work {M Buffer Runs Rows Owed : Type}
    (mem : memory.Memory M Buffer Runs Rows Owed)
    (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (self : Tcp M Buffer Runs Rows Owed) {F R O : Nat}
    (hF : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.flight.len.val ≤ F)
    (hR : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.sacked.len.val ≤ R)
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) (why : fictionet_interface_datagrams.SendRefusal) :
    Bounded (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem self now why)
      (9050 + Tcp.step_clock.cost + 6 * O + output.Conn.refused_after_sent.cost + icmp.Conn.limit_segment.cost +
        icmp.Conn.resolution_failed_v6.cost + flight.Flight.is_short.cost + ring.Ring.capacity.cost +
        flight.flight_runs_for.cost + flight.Flight.more_runs.cost + 49 * F + 5 * R) := by
  unfold Counted.Bounded
  intro r c h
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent at h
  obtain ⟨_, _, _, tick, h, _⟩ := Counted.run_bind_inv_explicit h
  dsimp only at h
  obtain ⟨refused, cost, _, step, grew, _⟩ := Counted.run_bind_inv_explicit h
  have := Counted.Bounded.tick.run_le tick
  suffices work : cost ≤ 9002 + Tcp.step_clock.cost + 6 * O + output.Conn.refused_after_sent.cost +
      icmp.Conn.limit_segment.cost + icmp.Conn.resolution_failed_v6.cost + 44 * F + 5 * R ∧
      PacketsLe mem refused.rows (F + 6) by
    have := (Tcp.grow_sent.work laws work.2 self.prepared).run_le grew
    omega
  have chosen : ∀ {s : Tcp M Buffer Runs Rows Owed} {next cost}, PacketsLe mem s.rows F →
      (∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i =
        ok (some conn) → conn.sacked.len.val ≤ R) → s.owed = self.owed →
      (Tcp.unsent_chosen mem s now).run = ok (next, cost) →
      cost ≤ 9000 + Tcp.step_clock.cost + 6 * O + output.Conn.refused_after_sent.cost + 44 * F + 5 * R ∧
        PacketsLe mem next.rows (F + 6) := fun flight sacked same run =>
    ⟨(Tcp.unsent_chosen.work mem laws.rows _ flight sacked (same ▸ hO) now).run_le run,
      unsent_chosen_packets laws.rows flight ((Tcp.unsent_chosen.erase mem _ now _).mpr ⟨_, run⟩)⟩
  cases why with
  | LocalNetwork =>
    have := chosen hF hR rfl step
    exact ⟨by omega, this.2⟩
  | TooLarge limit =>
    have := (Tcp.too_large_chosen.work mem laws.rows self hF hR hO now _).run_le step
    exact ⟨by omega, too_large_chosen_packets laws.rows hF ((Tcp.too_large_chosen.erase mem self now _ _).mpr ⟨_, step⟩)⟩
  | Arguments | NoRoute =>
    obtain ⟨_, _, _, isRow, step, _⟩ := Counted.run_bind_inv_explicit step
    have := ((Tcp.prepared_is_row.bounded mem self).mono (by decide : _ ≤ 1)).run_le isRow
    rcases Counted.run_ite_inv step with ⟨-, step⟩ | ⟨-, step⟩
    · have := (Tcp.deferred_chosen.work mem self hO now).run_le step
      exact ⟨by omega, (deferred_chosen_packets laws.rows hF ((Tcp.deferred_chosen.erase mem self now _).mpr ⟨_, step⟩)).more 6⟩
    · have := chosen hF hR rfl step
      exact ⟨by omega, this.2⟩
  | AddressUnreachable6 =>
    obtain ⟨⟨table, prepared, owed⟩, _, _, read, sent, _⟩ := Counted.run_bind_inv_explicit step
    dsimp only at sent
    have chosen {next cost} := @chosen { self with rows := table, prepared, reports_owed := owed } next cost
    dsimp only at chosen
    split at read
    · obtain ⟨same, _⟩ := Counted.run_pure_value_ok read
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, _, _⟩ := same
      have := chosen hF hR rfl sent
      exact ⟨by omega, this.2⟩
    · obtain ⟨same, _⟩ := Counted.run_pure_value_ok read
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, _, _⟩ := same
      have := chosen hF hR rfl sent
      exact ⟨by omega, this.2⟩
    · obtain ⟨⟨slot, write⟩, _, _, accessed, updated, _⟩ := Counted.run_bind_inv_explicit read
      have := (Counted.Bounded.storage _).run_le accessed
      have native := Counted.run_storage_ok accessed
      cases slot with
      | none =>
        dsimp only at updated
        obtain ⟨⟨_, _⟩, _, _, idle, written, _⟩ := Counted.run_bind_inv_explicit updated
        obtain ⟨sameIdle, _⟩ := Counted.run_pure_value_ok idle
        obtain ⟨writeRows, markOwed⟩ := Prod.mk.inj sameIdle
        rw [writeRows, markOwed] at written
        obtain ⟨same, _⟩ := Counted.run_pure_value_ok written
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, _, _⟩ := same
        have kept := laws.rows.2.2.2 self.rows _ write native
        have := chosen (by simpa only [kept] using hF) (by simpa only [kept] using hR) rfl sent
        exact ⟨by omega, this.2⟩
      | some conn =>
        dsimp only at updated
        obtain ⟨⟨_, _⟩, _, _, reported, written, _⟩ := Counted.run_bind_inv_explicit updated
        obtain ⟨value, _, _, failure, framed, _⟩ := Counted.run_bind_inv_explicit reported
        have := (icmp.Conn.resolution_failed_v6.bounded _ _ _ _ conn).run_le failure
        have nativeFailure := (icmp.Conn.resolution_failed_v6.erase _ _ _ _ conn _).mpr ⟨_, failure⟩
        rw [TcpEffect.conn_resolution_failed_v6_eq mem] at nativeFailure
        obtain rfl := (Library.ok_inj nativeFailure).symm
        obtain ⟨sameFrame, _⟩ := Counted.run_pure_value_ok framed
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameFrame
        obtain ⟨same, _⟩ := Counted.run_pure_value_ok written
        simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, _, _⟩ := same
        have flight : (TcpEffect.failedResolutionRow conn).flight.len.val ≤ conn.flight.len.val := by
          cases report : conn.settings.reports <;> simp [TcpEffect.failedResolutionRow, report]
        have sacked : (TcpEffect.failedResolutionRow conn).sacked.len.val ≤ conn.sacked.len.val := by
          cases report : conn.settings.reports <;> simp [TcpEffect.failedResolutionRow, report]
        have := chosen (rows_written_le laws.rows native _ (fun row => row.flight.len.val) hF flight.trans)
          (rows_written_le laws.rows native _ (fun row => row.sacked.len.val) hR sacked.trans) rfl sent
        exact ⟨by omega, this.2⟩

end fictionet_layer_tcp.Counted
