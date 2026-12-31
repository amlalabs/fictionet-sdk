import TcpLayer.Effect.Output.ArmDeferredFirst
import TcpLayer.Effect.Output.RefusedAfterSent
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteResetFrame
import TcpWork.Calls.IcmpConnPathMtu
import TcpWork.Calls.RowsRead
import TcpWork.Keeps.SentPackets

/-! # The groups in the rows after the chosen segment

A row has at most six groups more after its segment went or was refused. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem PacketsLe.more {table : Rw} {F : Nat} (packets : PacketsLe mem table F) (G : Nat) :
    PacketsLe mem table (F + G) :=
  fun i conn found => (packets i conn found).trans (Nat.le_add_right _ _)

/-- A table with one row written back. -/
theorem PacketsLe.write {table : Rw} {F G : Nat} (packets : PacketsLe mem table F)
    (law : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {row written : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut table at_ = ok (some row, back))
    (grows : written.flight.len.val ≤ row.flight.len.val + G) : PacketsLe mem (back (some written)) (F + G) :=
  rows_written_le law read written (fun x => x.flight.len.val)
    (packets.more G)
    fun _ => grows.trans (Nat.add_le_add_right (packets at_ row (rows_row_of_row_mut law read)) G)

section
variable {s next : Tcp M Bf Rn Rw Ow} {now : U64} {F : Nat}
  (law : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
  (packets : PacketsLe mem s.rows F)

include law packets

theorem write_chosen_packets {out out' : Slice U8}
    (run : _root_.fictionet_layer_tcp.Tcp.write_chosen mem s now out = ok (next, out')) :
    PacketsLe mem next.rows (F + 6) := by
  have same := packets.more 6
  rw [TcpEffect.Tcp.write_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok, TcpLayerStepClock.stepped_eq] at run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨rfl, -⟩ := Library.ok_pair_inj run; exact same
  · obtain ⟨⟨_, _⟩, reset, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
    obtain ⟨_, _, take, rfl | rfl⟩ := TcpEffect.write_reset_frame reset <;>
      (obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape take; exact same)
  · obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨table, _⟩, edit, run⟩ := Library.bind_ok_inv run
    have written : PacketsLe mem table (F + 6) := by
      cases slot with
      | none =>
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj edit
        rw [law.2.2.2 _ _ back read]; exact same
      | some row =>
        obtain ⟨⟨_, _⟩, _, edit⟩ := Library.bind_ok_inv edit
        simp only [uncurry_apply_pair] at edit
        split at edit
        · obtain ⟨_, _, edit⟩ := Library.bind_ok_inv edit
          obtain ⟨_, sent, edit⟩ := Library.bind_ok_inv edit
          obtain ⟨rfl, -⟩ := Library.ok_pair_inj edit
          have went := sent_packets sent
          exact packets.write law read went
        · obtain ⟨rfl, -⟩ := Library.ok_pair_inj edit
          exact packets.write law read (Nat.le_add_right _ _)
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run <;> (obtain ⟨rfl, -⟩ := Library.ok_pair_inj run; exact written)

theorem unsent_chosen_packets (run : _root_.fictionet_layer_tcp.Tcp.unsent_chosen mem s now = ok next) :
    PacketsLe mem next.rows (F + 6) := by
  have same := packets.more 6
  rw [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok, TcpLayerStepClock.stepped_eq] at run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain rfl := Library.ok_inj run; exact same
  · obtain ⟨⟨_, _⟩, take, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape take
    exact same
  · obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨table, edit, run⟩ := Library.bind_ok_inv run
    have written : PacketsLe mem table (F + 6) := by
      cases slot with
      | none =>
        obtain rfl := Library.ok_inj edit
        rw [law.2.2.2 _ _ back read]; exact same
      | some row =>
        obtain ⟨_, _, edit⟩ := Library.bind_ok_inv edit
        obtain ⟨sent, went, edit⟩ := Library.bind_ok_inv edit
        obtain ⟨refused, refuse, edit⟩ := Library.bind_ok_inv edit
        obtain rfl := Library.ok_inj edit
        have kept : refused.flight = sent.flight := by
          cases TcpEffect.refused_after_sent_to_run _ _ _ _ refuse <;> rfl
        have went := sent_packets went
        rw [← kept] at went
        exact packets.write law read went
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run <;> (obtain rfl := Library.ok_inj run; exact written)

theorem deferred_chosen_packets (run : _root_.fictionet_layer_tcp.Tcp.deferred_chosen mem s now = ok next) :
    PacketsLe mem next.rows F := by
  rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok, TcpLayerStepClock.stepped_eq] at run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain rfl := Library.ok_inj run; exact packets
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run; exact packets
    · obtain ⟨⟨_, _⟩, take, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape take
      exact packets
  · obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨table, _⟩, edit, run⟩ := Library.bind_ok_inv run
    have written : PacketsLe mem table F := by
      cases slot with
      | none =>
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj edit
        rw [law.2.2.2 _ _ back read]; exact packets
      | some row =>
        obtain ⟨_, arm, edit⟩ := Library.bind_ok_inv edit
        simp only [TcpEffect.start_wait_eq, TcpEffect.put_off_eq, bind_ok] at edit
        obtain ⟨rfl, -⟩ := Library.ok_pair_inj edit
        refine packets.write (G := 0) law read ?_
        rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨-, rfl⟩ <;> exact Nat.le_refl _
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run <;> (obtain rfl := Library.ok_inj run; exact written)

theorem too_large_chosen_packets {limit : icmp.Limit}
    (run : _root_.fictionet_layer_tcp.Tcp.too_large_chosen mem s now limit = ok next) :
    PacketsLe mem next.rows (F + 6) := by
  rw [TcpEffect.Tcp.too_large_chosen_eq] at run
  split at run
  · exact unsent_chosen_packets law packets run
  · exact unsent_chosen_packets law packets run
  · obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
    cases slot with
    | none => exact unsent_chosen_packets law (by rw [law.2.2.2 _ _ back read]; exact packets) run
    | some row =>
      obtain ⟨limited, limit, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, counted⟩ := (icmp.Conn.limit_segment.erase _ _ _ _ _ _ _ _ _).mp limit
      have written : PacketsLe mem (back (some limited)) F :=
        packets.write (G := 0) law read (icmp.Conn.limit_segment_tables _ _ _ _ _ _ _ _ counted).1.le
      split at run
      · simp only [TcpLayerStepClock.step_clock_eq, bind_ok, TcpLayerStepClock.stepped_eq, uncurry_apply_pair] at run
        obtain rfl := Library.ok_inj run
        exact written.more 6
      · exact unsent_chosen_packets law written run

end

end fictionet_layer_tcp.Counted
