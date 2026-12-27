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

/-- The state CLOSED. -/
def tcpStateClosed : conn.State → Bool
  | .Closed => true
  | _ => false

/-- The name of the host call a CLOSE or an ABORT at a place is. At a place that holds a row that is
neither closed nor orphaned it is the row's own name. Else the native code refuses without a name:
the call stands as one of a name no row at the place has, generation 0, or 1 where the row's is 0. -/
def tcpPlaceName {B G : Type} (at_ : Usize) : Option (conn.Conn B G) → fictionet_interface_streams.tcp.TcpName
  | none => ⟨at_, 0#u64⟩
  | some row =>
    if tcpStateClosed row.incarnation.state || row.orphaned
    then ⟨at_, if row.generation = 0#u64 then 1#u64 else 0#u64⟩
    else ⟨at_, row.generation⟩

/-- The name is one of the place. -/
theorem tcpPlaceName_at {B G : Type} (at_ : Usize) (place : Option (conn.Conn B G)) :
    tcpPlaceName at_ place = ⟨at_, (tcpPlaceName at_ place).generation⟩ := by
  cases place with
  | none => rfl
  | some row => simp only [tcpPlaceName]; split <;> rfl

/-- `stream.Tcp.close_at` matches a `Tcp.host_call (.Close nm)` on the same
row-agreeing table for every row state and timestamp, with the name `tcpPlaceName` gives. -/
theorem tcp_close_at_to_host_call_named (law : RowsLawful rowOps)
    {host next : Host} {other : C} {now : U64} {at_ : Usize}
    {res : Option (core.result.Result Unit fictionet_interface_streams.tcp.TcpError)}
    (same : RowsAgree rowOps host.rows other)
    (run : stream.Tcp.close_at tcpMem host now at_ = ok (res, next)) :
    ∃ val put ans out,
      fictionet_core.layer.Rows.row_mut rowOps host.rows at_ = ok (val, put) ∧
      Tcp.host_call tcpMem { host with rows := other } now (.Close (tcpPlaceName at_ val)) =
        ok (ans, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out ∧
      next.too_big = host.too_big := by
  unfold stream.Tcp.close_at at run
  obtain ⟨⟨now1, s1⟩, hclk, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨hclk', hr1, htb1⟩ := tcp_step_clock_rows_too_big (other := other) hclk
  have same1 : RowsAgree rowOps s1.rows other := hr1.symm ▸ same
  obtain ⟨val, putL, putR, brL, brR, hbk⟩ := same1.borrow law at_
  have read : fictionet_core.layer.Rows.row_mut rowOps host.rows at_ = ok (val, putL) := by rw [← hr1]; exact brL
  rw [brL, Std.bind_ok] at run
  simp only [Std.uncurry_apply_pair] at run
  cases val with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine ⟨none, putL, .Refused .ConnectionDoesNotExist, putR none, read, ?_, hbk, htb1⟩
    rw [show tcpPlaceName (B := B) (G := G) at_ none = ⟨at_, 0#u64⟩ from rfl]
    rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
    simp only [Std.uncurry_apply_pair, Tcp.host_close, brR, Std.bind_ok]
  | some rw0 =>
    obtain ⟨⟨st, b⟩, hst, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have hb : b = tcpStateClosed rw0.incarnation.state := by
      cases h : rw0.incarnation.state <;> simp only [h, ok.injEq, Prod.mk.injEq] at hst <;> exact hst.2.symm
    have hstEq : st = rw0.incarnation.state := by
      cases h : rw0.incarnation.state <;> simp only [h, ok.injEq, Prod.mk.injEq] at hst <;> exact hst.1.symm
    subst hstEq
    subst hb
    split at run
    · rename_i hdead
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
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
      refine ⟨some rw0, putL, .Refused .ConnectionDoesNotExist, putR (some rw0), read, ?_, hbk rw0, htb1⟩
      rw [show tcpPlaceName at_ (some rw0) = ⟨at_, badGen⟩ by simp only [tcpPlaceName, hdead, ↓reduceIte]; rfl]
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
        refine ⟨some rw0, putL, .Taken, putR (some rw1), read, ?_, hbk rw1, htb1⟩
        rw [show tcpPlaceName at_ (some rw0) = ⟨at_, rw0.generation⟩ by simp only [tcpPlaceName, hlive]; rfl]
        rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
        simp only [Std.uncurry_apply_pair, Tcp.host_close, brR, Std.bind_ok, hnm, ↓reduceIte,
          hi, hcl, hb1]
      | Err e =>
        obtain ⟨te, hte, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        refine ⟨some rw0, putL, .Refused te, putR (some rw1), read, ?_, hbk rw1, htb1⟩
        rw [show tcpPlaceName at_ (some rw0) = ⟨at_, rw0.generation⟩ by simp only [tcpPlaceName, hlive]; rfl]
        rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
        simp only [Std.uncurry_apply_pair, Tcp.host_close, brR, Std.bind_ok, hnm, ↓reduceIte,
          hi, hcl, hb1, hte]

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
      next.too_big = host.too_big :=
  let ⟨_, _, ans, out, _, rest⟩ := tcp_close_at_to_host_call_named law same run
  ⟨_, ans, out, rest⟩

/-- `stream.Tcp.abort_at` matches a `Tcp.host_call (.Abort nm)` on the same
row-agreeing table for every row state and timestamp, with the name `tcpPlaceName` gives. -/
theorem tcp_abort_at_to_host_call_named (law : RowsLawful rowOps)
    {host next : Host} {other : C} {now : U64} {at_ : Usize} {res : Option Bool}
    (same : RowsAgree rowOps host.rows other)
    (run : stream.Tcp.abort_at tcpMem host now at_ = ok (res, next)) :
    ∃ val put ans out,
      fictionet_core.layer.Rows.row_mut rowOps host.rows at_ = ok (val, put) ∧
      Tcp.host_call tcpMem { host with rows := other } now (.Abort (tcpPlaceName at_ val)) =
        ok (ans, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out ∧
      next.too_big = host.too_big := by
  unfold stream.Tcp.abort_at at run
  obtain ⟨⟨now1, s1⟩, hclk, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨hclk', hr1, htb1⟩ := tcp_step_clock_rows_too_big (other := other) hclk
  have same1 : RowsAgree rowOps s1.rows other := hr1.symm ▸ same
  obtain ⟨val, putL, putR, brL, brR, hbk⟩ := same1.borrow law at_
  have read : fictionet_core.layer.Rows.row_mut rowOps host.rows at_ = ok (val, putL) := by rw [← hr1]; exact brL
  rw [brL, Std.bind_ok] at run
  simp only [Std.uncurry_apply_pair] at run
  cases val with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine ⟨none, putL, .Refused .ConnectionDoesNotExist, putR none, read, ?_, hbk, htb1⟩
    rw [show tcpPlaceName (B := B) (G := G) at_ none = ⟨at_, 0#u64⟩ from rfl]
    rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
    simp only [Std.uncurry_apply_pair, Tcp.host_abort, brR, Std.bind_ok]
  | some rw0 =>
    obtain ⟨⟨st, b⟩, hst, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have hb : b = tcpStateClosed rw0.incarnation.state := by
      cases h : rw0.incarnation.state <;> simp only [h, ok.injEq, Prod.mk.injEq] at hst <;> exact hst.2.symm
    have hstEq : st = rw0.incarnation.state := by
      cases h : rw0.incarnation.state <;> simp only [h, ok.injEq, Prod.mk.injEq] at hst <;> exact hst.1.symm
    subst hstEq
    subst hb
    split at run
    · rename_i hdead
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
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
      refine ⟨some rw0, putL, .Refused .ConnectionDoesNotExist, putR (some rw0), read, ?_, hbk rw0, htb1⟩
      rw [show tcpPlaceName at_ (some rw0) = ⟨at_, badGen⟩ by simp only [tcpPlaceName, hdead, ↓reduceIte]; rfl]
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
        refine ⟨some rw0, putL, .Taken, putR (some rw2), read, ?_, hbk rw2, htb1⟩
        rw [show tcpPlaceName at_ (some rw0) = ⟨at_, rw0.generation⟩ by simp only [tcpPlaceName, hlive]; rfl]
        rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
        simp only [Std.uncurry_apply_pair, Tcp.host_abort, brR, Std.bind_ok, hnm, ↓reduceIte,
          hi, hb1, hrw1, hab, hb2]
      | Err e =>
        have hte : ∃ te, tcp_error_of e = ok te := by cases e <;> exact ⟨_, rfl⟩
        obtain ⟨te, hte⟩ := hte
        refine ⟨some rw0, putL, .Refused te, putR (some rw2), read, ?_, hbk rw2, htb1⟩
        rw [show tcpPlaceName at_ (some rw0) = ⟨at_, rw0.generation⟩ by simp only [tcpPlaceName, hlive]; rfl]
        rw [TcpEffect.Tcp.host_call_eq, hclk', Std.bind_ok]
        simp only [Std.uncurry_apply_pair, Tcp.host_abort, brR, Std.bind_ok, hnm, ↓reduceIte,
          hi, hb1, hrw1, hab, hb2, hte]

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
      next.too_big = host.too_big :=
  let ⟨_, _, ans, out, _, rest⟩ := tcp_abort_at_to_host_call_named law same run
  ⟨_, ans, out, rest⟩

end TcpStreamRows

#print axioms tcp_readable_rows
#print axioms tcp_send_room_rows
#print axioms tcp_close_at_to_host_call_named
#print axioms tcp_abort_at_to_host_call_named
#print axioms tcp_close_at_to_host_call_rows
#print axioms tcp_abort_at_to_host_call_rows

end StackGlue.Poll
