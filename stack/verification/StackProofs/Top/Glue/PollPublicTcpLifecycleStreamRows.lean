import StackProofs.Top.Glue.PollPublicTcpLifecycleHostRows
import FictionetLayerTcp.Groups.stream_Tcp_send_room
import FictionetLayerTcp.Groups.stream_Tcp_close_at
import FictionetLayerTcp.Groups.stream_Tcp_abort_at

/-! # Row-agreement replay for TCP stream helpers (`readable`, `send_room`, `close_at`, `abort_at`)

Transports `stream.Tcp.readable` and `stream.Tcp.send_room` across `RowsAgree`
and shows that `stream.Tcp.close_at` and `stream.Tcp.abort_at` match an exact
`Tcp.host_call` (`.Close` / `.Abort`) across `RowsAgree` for every row state
and timestamp. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section TcpStreamRows

variable {M B G C O : Type} {tcpMem : memory.Memory M B G C O}

local notation "rowOps" => tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Host" => fictionet_layer_tcp.Tcp M B G C O

/-- `stream.Tcp.readable` is row-observationally invariant across `RowsAgree`. -/
theorem tcp_readable_rows {host : Host} {other : C}
    {nm : fictionet_interface_streams.tcp.TcpName}
    (same : RowsAgree rowOps host.rows other) :
    stream.Tcp.readable tcpMem { host with rows := other } nm =
      stream.Tcp.readable tcpMem host nm := by
  unfold stream.Tcp.readable stream.Tcp.named
  dsimp only
  rw [← same.row nm.row]

/-- `stream.Tcp.send_room` returns identical free runs and row-agreeing writebacks
across `RowsAgree`. -/
theorem tcp_send_room_rows (law : RowsLawful rowOps)
    {host : Host} {other : C} {nm : fictionet_interface_streams.tcp.TcpName}
    {room : Option (Slice U8 × Slice U8)}
    {backL : Option (Slice U8 × Slice U8) → Host}
    (same : RowsAgree rowOps host.rows other)
    (run : stream.Tcp.send_room tcpMem host nm = ok (room, backL)) :
    ∃ backR,
      stream.Tcp.send_room tcpMem { host with rows := other } nm = ok (room, backR) ∧
      ∀ written,
        backL written = { host with rows := (backL written).rows } ∧
        backR written = { host with rows := (backR written).rows } ∧
        RowsAgree rowOps (backL written).rows (backR written).rows := by
  obtain ⟨val, nmL, nmR, hnmL, hnmR, hbk⟩ := tcp_named_mut_rows law same (slot := nm)
  unfold stream.Tcp.send_room at run ⊢
  rw [hnmL, Std.bind_ok] at run
  rw [hnmR, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at run ⊢
  cases val with
  | none =>
    dsimp only at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨fun _ => nmR none, rfl, fun _ => hbk none⟩
  | some rw0 =>
    dsimp only at run ⊢
    obtain ⟨⟨runs, rback⟩, hfr, run⟩ := Library.bind_ok_inv run
    rw [hfr, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨fun w => nmR (some { rw0 with send_buffer := rback w }), rfl,
      fun w => hbk { rw0 with send_buffer := rback w }⟩

/-- `stream.Tcp.close_at` matches a `Tcp.host_call (.Close nm)` on the same
row-agreeing table for every row state and timestamp. -/
theorem tcp_close_at_to_host_call_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {now : U64} {at_ : Usize}
    {res : Option (core.result.Result Unit fictionet_interface_streams.tcp.TcpError)}
    (same : RowsAgree rowOps host.rows other)
    (run : stream.Tcp.close_at tcpMem host now at_ = ok (res, next)) :
    ∃ nm ans out,
      Tcp.host_call tcpMem { host with rows := other } now (.Close nm) =
        ok (ans, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out ∧
      next.too_big = host.too_big := by
  unfold stream.Tcp.close_at at run
  obtain ⟨⟨now1, s1⟩, hclk, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨hclk', hr1, htb1⟩ := tcp_step_clock_rows_too_big (other := other) hclk
  have same1 : RowsAgree rowOps s1.rows other := hr1.symm ▸ same
  obtain ⟨val, putL, putR, brL, brR, hbk⟩ := same1.borrow law at_
  rw [brL, Std.bind_ok] at run
  simp only [Std.uncurry_apply_pair] at run
  cases val with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine ⟨⟨at_, 0#u64⟩, .Refused .ConnectionDoesNotExist, putR none, ?_, hbk, htb1⟩
    rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
    simp only [Std.uncurry_apply_pair, Tcp.host_close, brR, Std.bind_ok]
  | some rw0 =>
    obtain ⟨⟨st, b⟩, hst, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have hstEq : st = rw0.incarnation.state := by
      cases h : rw0.incarnation.state <;> simp only [h, ok.injEq, Prod.mk.injEq] at hst <;> exact hst.1.symm
    subst hstEq
    split at run
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      let badGen : U64 := if rw0.generation = 0#u64 then 1#u64 else 0#u64
      have hne : (rw0.generation = badGen) = false := by
        dsimp only [badGen]; split <;> rename_i h <;> simp [h]
      have hnm : conn.Conn.matches_name
          tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst
          tcpMem.coreconvertAsRefSelf_RunsSliceRunInst tcpMem.coreconvertAsMutSelf_RunsSliceRunInst
          rw0 badGen = ok false := by
        unfold conn.Conn.matches_name; split
        · rfl
        · simp [hne]
      refine ⟨⟨at_, badGen⟩, .Refused .ConnectionDoesNotExist, putR (some rw0), ?_, hbk rw0, htb1⟩
      rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
      simp only [Std.uncurry_apply_pair, Tcp.host_close, brR, Std.bind_ok, hnm, Bool.false_eq_true, ↓reduceIte]
    · rename_i hlive
      have hnotOrph : rw0.orphaned = false := by
        cases ho : rw0.orphaned
        · rfl
        · exfalso; exact hlive (by simp [ho])
      have hnm : conn.Conn.matches_name
          tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst
          tcpMem.coreconvertAsRefSelf_RunsSliceRunInst tcpMem.coreconvertAsMutSelf_RunsSliceRunInst
          rw0 rw0.generation = ok true := by
        unfold conn.Conn.matches_name; simp [hnotOrph]
      obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨r, rw1⟩, hcl, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨b1, hb1, run⟩ := Library.bind_ok_inv run
      cases r with
      | Ok _ =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        refine ⟨⟨at_, rw0.generation⟩, .Taken, putR (some rw1), ?_, hbk rw1, htb1⟩
        rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
        simp only [Std.uncurry_apply_pair, Tcp.host_close, brR, Std.bind_ok, hnm, ↓reduceIte,
          hi, hcl, hb1]
      | Err e =>
        obtain ⟨te, hte, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        refine ⟨⟨at_, rw0.generation⟩, .Refused te, putR (some rw1), ?_, hbk rw1, htb1⟩
        rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
        simp only [Std.uncurry_apply_pair, Tcp.host_close, brR, Std.bind_ok, hnm, ↓reduceIte,
          hi, hcl, hb1, hte]

/-- `stream.Tcp.abort_at` matches a `Tcp.host_call (.Abort nm)` on the same
row-agreeing table for every row state and timestamp. -/
theorem tcp_abort_at_to_host_call_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {now : U64} {at_ : Usize} {res : Option Bool}
    (same : RowsAgree rowOps host.rows other)
    (run : stream.Tcp.abort_at tcpMem host now at_ = ok (res, next)) :
    ∃ nm ans out,
      Tcp.host_call tcpMem { host with rows := other } now (.Abort nm) =
        ok (ans, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out ∧
      next.too_big = host.too_big := by
  unfold stream.Tcp.abort_at at run
  obtain ⟨⟨now1, s1⟩, hclk, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨hclk', hr1, htb1⟩ := tcp_step_clock_rows_too_big (other := other) hclk
  have same1 : RowsAgree rowOps s1.rows other := hr1.symm ▸ same
  obtain ⟨val, putL, putR, brL, brR, hbk⟩ := same1.borrow law at_
  rw [brL, Std.bind_ok] at run
  simp only [Std.uncurry_apply_pair] at run
  cases val with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine ⟨⟨at_, 0#u64⟩, .Refused .ConnectionDoesNotExist, putR none, ?_, hbk, htb1⟩
    rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
    simp only [Std.uncurry_apply_pair, Tcp.host_abort, brR, Std.bind_ok]
  | some rw0 =>
    obtain ⟨⟨st, b⟩, hst, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have hstEq : st = rw0.incarnation.state := by
      cases h : rw0.incarnation.state <;> simp only [h, ok.injEq, Prod.mk.injEq] at hst <;> exact hst.1.symm
    subst hstEq
    split at run
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      let badGen : U64 := if rw0.generation = 0#u64 then 1#u64 else 0#u64
      have hne : (rw0.generation = badGen) = false := by
        dsimp only [badGen]; split <;> rename_i h <;> simp [h]
      have hnm : conn.Conn.matches_name
          tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst
          tcpMem.coreconvertAsRefSelf_RunsSliceRunInst tcpMem.coreconvertAsMutSelf_RunsSliceRunInst
          rw0 badGen = ok false := by
        unfold conn.Conn.matches_name; split
        · rfl
        · simp [hne]
      refine ⟨⟨at_, badGen⟩, .Refused .ConnectionDoesNotExist, putR (some rw0), ?_, hbk rw0, htb1⟩
      rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
      simp only [Std.uncurry_apply_pair, Tcp.host_abort, brR, Std.bind_ok, hnm, Bool.false_eq_true, ↓reduceIte]
    · rename_i hlive
      have hnotOrph : rw0.orphaned = false := by
        cases ho : rw0.orphaned
        · rfl
        · exfalso; exact hlive (by simp [ho])
      have hnm : conn.Conn.matches_name
          tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst
          tcpMem.coreconvertAsRefSelf_RunsSliceRunInst tcpMem.coreconvertAsMutSelf_RunsSliceRunInst
          rw0 rw0.generation = ok true := by
        unfold conn.Conn.matches_name; simp [hnotOrph]
      obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
      obtain ⟨b1, hb1, run⟩ := Library.bind_ok_inv run
      obtain ⟨rw1, hrw1, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨r, rw2⟩, hab, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨b2, hb2, run⟩ := Library.bind_ok_inv run
      obtain ⟨b3, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      cases r with
      | Ok _ =>
        refine ⟨⟨at_, rw0.generation⟩, .Taken, putR (some rw2), ?_, hbk rw2, htb1⟩
        rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
        simp only [Std.uncurry_apply_pair, Tcp.host_abort, brR, Std.bind_ok, hnm, ↓reduceIte,
          hi, hb1, hrw1, hab, hb2]
      | Err e =>
        have hte : ∃ te, tcp_error_of e = ok te := by cases e <;> exact ⟨_, rfl⟩
        obtain ⟨te, hte⟩ := hte
        refine ⟨⟨at_, rw0.generation⟩, .Refused te, putR (some rw2), ?_, hbk rw2, htb1⟩
        rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
        simp only [Std.uncurry_apply_pair, Tcp.host_abort, brR, Std.bind_ok, hnm, ↓reduceIte,
          hi, hb1, hrw1, hab, hb2, hte]

end TcpStreamRows

#print axioms tcp_readable_rows
#print axioms tcp_send_room_rows
#print axioms tcp_close_at_to_host_call_rows
#print axioms tcp_abort_at_to_host_call_rows

end StackGlue.Poll
