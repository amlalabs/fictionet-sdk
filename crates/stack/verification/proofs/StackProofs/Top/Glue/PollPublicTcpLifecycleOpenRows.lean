import StackProofs.Top.Glue.PollClosingSweepSettle
import CoreProofs.Lemmas.Loop.Admissible
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.HostOpenActive

/-! # Row-agreement replay for TCP clock, named-row lookup, and OPEN host calls

Transports `Tcp.step_clock`, `Tcp.flush_row_reset`, `stream.Tcp.named_mut`,
`Tcp.host_open_passive`, and `Tcp.host_open_active` across `RowsAgree` using
only `RowsLawful`, preserving `too_big` verbatim. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section TcpOpenRows

variable {M B G C O : Type} {tcpMem : memory.Memory M B G C O}

local notation "rowOps" => tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Host" => fictionet_layer_tcp.Tcp M B G C O

theorem tcp_step_clock_rows_too_big {host next : Host} {other : C} {now t : U64}
    (run : Tcp.step_clock tcpMem host now = ok (t, next)) :
    Tcp.step_clock tcpMem { host with rows := other } now = ok (t, { next with rows := other }) ∧
    next.rows = host.rows ∧ next.too_big = host.too_big := by
  rw [TcpLayerStepClock.step_clock_ite] at run ⊢
  dsimp only at run ⊢
  by_cases hgt : TcpLayerStepClock.clockAt now > host.clock
  · simp only [hgt, ↓reduceIte] at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl, rfl⟩
  · simp only [hgt, ↓reduceIte] at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl, rfl⟩

theorem tcp_flush_row_reset_too_big {host next : Host} {at_ : Usize}
    (hfl : Tcp.flush_row_reset tcpMem host at_ = ok next) :
    next.too_big = host.too_big := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect tcpMem host at_ next).mp hfl with
  | vacant _ => rfl
  | quiet _ _ => rfl
  | owed _ _ howe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame tcpMem howe
    rfl

private theorem tcp_row_reusable_rows {host : Host} {other : C} {at_ : Usize}
    (same : RowsAgree rowOps host.rows other) :
    Tcp.row_reusable tcpMem { host with rows := other } at_ = Tcp.row_reusable tcpMem host at_ := by
  unfold Tcp.row_reusable
  dsimp only
  rw [← same.row at_]

private theorem tcp_connect_conflicts_loop_rows
    {left right : C} {skip count : Usize} {ends : conn.Ends}
    (same : RowsAgree rowOps left right) :
    ∀ i b, Tcp.connect_conflicts_loop tcpMem left skip ends count i = ok b →
      Tcp.connect_conflicts_loop tcpMem right skip ends count i = ok b := by
  apply Tcp.connect_conflicts_loop.fixpoint_induct tcpMem left skip ends count
    (motive := fun loop => ∀ i b, loop i = ok b →
      Tcp.connect_conflicts_loop tcpMem right skip ends count i = ok b)
  · exact Loop.answers_admissible1 _
  · intro loop ih i b hrun
    rw [Tcp.connect_conflicts_loop.eq_def]
    dsimp only at hrun ⊢
    by_cases hlt : i < count
    · rw [ite_eq_left hlt] at hrun ⊢
      by_cases hne : (i != skip) = true
      · rw [ite_eq_left hne] at hrun ⊢
        obtain ⟨o, hrow, hrun⟩ := Library.bind_ok_inv hrun
        have hrow' : (rowOps).row right i = ok o := (same.row i).symm.trans hrow
        rw [hrow', Std.bind_ok]
        cases o with
        | none =>
          dsimp only at hrun ⊢
          obtain ⟨i1, hi1, hrun⟩ := Library.bind_ok_inv hrun
          rw [hi1, Std.bind_ok]
          exact ih i1 b hrun
        | some row =>
          dsimp only at hrun ⊢
          obtain ⟨b0, hb0, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨b1, hb1, hrun⟩ := Library.bind_ok_inv hrun
          rw [hb0, Std.bind_ok, hb1, Std.bind_ok]
          by_cases hhit : ((decide (¬ b0 = true) && b1) = true)
          · rw [ite_eq_left hhit] at hrun ⊢; exact hrun
          · rw [ite_eq_right hhit] at hrun ⊢
            obtain ⟨i1, hi1, hrun⟩ := Library.bind_ok_inv hrun
            rw [hi1, Std.bind_ok]
            exact ih i1 b hrun
      · rw [ite_eq_right hne] at hrun ⊢
        obtain ⟨i1, hi1, hrun⟩ := Library.bind_ok_inv hrun
        rw [hi1, Std.bind_ok]
        exact ih i1 b hrun
    · rw [ite_eq_right hlt] at hrun ⊢
      exact hrun

private theorem tcp_connect_conflicts_rows {host : Host} {other : C}
    {skip : Usize} {ends : conn.Ends} {b : Bool}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.connect_conflicts tcpMem host skip ends = ok b) :
    Tcp.connect_conflicts tcpMem { host with rows := other } skip ends = ok b := by
  unfold Tcp.connect_conflicts at run ⊢
  dsimp only
  obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  rw [← same.count, hcnt, Std.bind_ok]
  exact tcp_connect_conflicts_loop_rows same 0#usize b run

/-- `stream.Tcp.named_mut` observes the same row and preserves `RowsAgree` on writeback. -/
theorem tcp_named_mut_rows (law : RowsLawful rowOps)
    {host : Host} {other : C} {slot : fictionet_interface_streams.tcp.TcpName}
    (same : RowsAgree rowOps host.rows other) :
    ∃ val backL backR,
      stream.Tcp.named_mut tcpMem host slot = ok (val, backL) ∧
      stream.Tcp.named_mut tcpMem { host with rows := other } slot = ok (val, backR) ∧
      match val with
      | none =>
        ∀ o, backL o = { host with rows := (backL o).rows } ∧
          backR o = { host with rows := (backR o).rows } ∧
          RowsAgree rowOps (backL o).rows (backR o).rows
      | some _ =>
        ∀ row', backL (some row') = { host with rows := (backL (some row')).rows } ∧
          backR (some row') = { host with rows := (backR (some row')).rows } ∧
          RowsAgree rowOps (backL (some row')).rows (backR (some row')).rows := by
  obtain ⟨o, putL, putR, brL, brR, hback⟩ := same.borrow law slot.row
  unfold stream.Tcp.named_mut
  dsimp only
  rw [brL, brR, Std.bind_ok, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases o with
  | none =>
    exact ⟨none, _, _, rfl, rfl, fun _ => ⟨rfl, rfl, hback⟩⟩
  | some row =>
    dsimp only
    have hm : ∃ b1, conn.Conn.matches_name
        tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst
        tcpMem.coreconvertAsRefSelf_RunsSliceRunInst tcpMem.coreconvertAsMutSelf_RunsSliceRunInst
        row slot.generation = ok b1 := by
      unfold conn.Conn.matches_name; split <;> exact ⟨_, rfl⟩
    obtain ⟨b1, hb1⟩ := hm
    cases row.incarnation.state <;>
    · simp only [Std.bind_ok, hb1]
      split
      · exact ⟨none, _, _, rfl, rfl, fun _ => ⟨rfl, rfl, hback row⟩⟩
      · exact ⟨some row, _, _, rfl, rfl, fun row' => ⟨rfl, rfl, hback row'⟩⟩

private theorem tcp_host_open_passive_body_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {row : Usize} {port : U16} {bv : conn.Bound}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (same : RowsAgree rowOps host.rows other)
    (hrun : ((do
      let b2 ← Tcp.row_reusable tcpMem host row
      if b2 then
        let self1 ← Tcp.flush_row_reset tcpMem host row
        let generation ← self1.generation + 1#u64
        let (o1, row_mut_back) ← (rowOps).row_mut self1.rows row
        match o1 with
        | none =>
          let t := row_mut_back none
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.InsufficientResources, { self1 with rows := t })
        | some c =>
          let (r, c1) ← user.Conn.open_passive
            tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst
            tcpMem.coreconvertAsRefSelf_RunsSliceRunInst tcpMem.coreconvertAsMutSelf_RunsSliceRunInst
            c port bv generation
          match r with
          | core.result.Result.Ok _ =>
            let t := row_mut_back (some c1)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Named { row, generation },
              { self1 with rows := t, generation })
          | core.result.Result.Err e =>
            let te ← tcp_error_of e
            let t := row_mut_back (some c1)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te, { self1 with rows := t })
      else ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
        fictionet_interface_streams.tcp.TcpError.InsufficientResources, host)) :
      Result (fictionet_interface_streams.tcp.TcpHostAnswer × Host)) = ok (ans, next)) :
    ∃ out, ((do
      let b2 ← Tcp.row_reusable tcpMem { host with rows := other } row
      if b2 then
        let self1 ← Tcp.flush_row_reset tcpMem { host with rows := other } row
        let generation ← self1.generation + 1#u64
        let (o1, row_mut_back) ← (rowOps).row_mut self1.rows row
        match o1 with
        | none =>
          let t := row_mut_back none
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.InsufficientResources, { self1 with rows := t })
        | some c =>
          let (r, c1) ← user.Conn.open_passive
            tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst
            tcpMem.coreconvertAsRefSelf_RunsSliceRunInst tcpMem.coreconvertAsMutSelf_RunsSliceRunInst
            c port bv generation
          match r with
          | core.result.Result.Ok _ =>
            let t := row_mut_back (some c1)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Named { row, generation },
              { self1 with rows := t, generation })
          | core.result.Result.Err e =>
            let te ← tcp_error_of e
            let t := row_mut_back (some c1)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te, { self1 with rows := t })
      else ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
        fictionet_interface_streams.tcp.TcpError.InsufficientResources, { host with rows := other })) :
      Result (fictionet_interface_streams.tcp.TcpHostAnswer × Host)) = ok (ans, { next with rows := out }) ∧
    RowsAgree rowOps next.rows out ∧ next.too_big = host.too_big := by
  rw [tcp_row_reusable_rows same]
  obtain ⟨b2, hb2, hrun⟩ := Library.bind_ok_inv hrun
  rw [hb2, Std.bind_ok]
  by_cases hre : b2 = true
  · simp only [hre, ↓reduceIte] at hrun ⊢
    obtain ⟨s1, hfl, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨r1, hfl', hag1, _⟩ := tcp_flush_row_reset_rows law same hfl
    have htb1 := tcp_flush_row_reset_too_big hfl
    rw [hfl', Std.bind_ok]
    obtain ⟨gen, hgen, hrun⟩ := Library.bind_ok_inv hrun
    dsimp only
    rw [hgen, Std.bind_ok]
    obtain ⟨val, putL, putR, brL, brR, hbk⟩ := hag1.borrow law row
    rw [brL, Std.bind_ok] at hrun
    rw [brR, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at hrun ⊢
    cases val with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
      exact ⟨putR none, rfl, hbk, htb1⟩
    | some c =>
      dsimp only at hrun ⊢
      obtain ⟨⟨r, c1⟩, hop, hrun⟩ := Library.bind_ok_inv hrun
      rw [hop, Std.bind_ok]
      simp only [Std.uncurry_apply_pair] at hrun ⊢
      cases r with
      | Ok _ =>
        dsimp only at hrun ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
        exact ⟨putR (some c1), rfl, hbk c1, htb1⟩
      | Err e =>
        dsimp only at hrun ⊢
        obtain ⟨te, hte, hrun⟩ := Library.bind_ok_inv hrun
        rw [hte, Std.bind_ok]
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
        exact ⟨putR (some c1), rfl, hbk c1, htb1⟩
  · rw [ite_eq_right hre] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    exact ⟨other, rfl, same, rfl⟩

theorem tcp_host_open_passive_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {row : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.host_open_passive tcpMem host row port bound = ok (ans, next)) :
    ∃ out,
      Tcp.host_open_passive tcpMem { host with rows := other } row port bound =
        ok (ans, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out ∧
      next.too_big = host.too_big := by
  unfold Tcp.host_open_passive at run ⊢
  dsimp only at run ⊢
  obtain ⟨bv, hbv, run⟩ := Library.bind_ok_inv run
  rw [hbv, Std.bind_ok]
  obtain ⟨o, hrow, run⟩ := Library.bind_ok_inv run
  have hrow' : (rowOps).row other row = ok o := (same.row row).symm.trans hrow
  rw [hrow', Std.bind_ok]
  by_cases hnone : core.option.Option.is_none o = true
  · rw [ite_eq_left hnone] at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨other, rfl, same, rfl⟩
  · rw [ite_eq_right hnone] at run ⊢
    cases o with
    | none => exact tcp_host_open_passive_body_rows law same run
    | some c =>
      dsimp only at run ⊢
      obtain ⟨o1, href, run⟩ := Library.bind_ok_inv run
      rw [href, Std.bind_ok]
      cases o1 with
      | none => exact tcp_host_open_passive_body_rows law same run
      | some e =>
        dsimp only at run ⊢
        obtain ⟨te, hte, run⟩ := Library.bind_ok_inv run
        rw [hte, Std.bind_ok]
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨other, rfl, same, rfl⟩

private theorem tcp_host_open_active_body_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {now : U64} {row : Usize}
    {net : fictionet_proto_tcp.segment.Network} {lport rport : U16} {mtu : U32}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (same : RowsAgree rowOps host.rows other)
    (hrun : ((do
      let b2 ← Tcp.row_reusable tcpMem host row
      if b2 then
        let b3 ← Tcp.owed_matches_ends tcpMem host { network := net, local_port := lport, remote_port := rport }
        if b3 then
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.InsufficientResources, host)
        else
          if TcpEffect.deviceMss net mtu = 0#u64 then
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
              fictionet_interface_streams.tcp.TcpError.InsufficientResources, host)
          else
            if lport = 0#u16 then
              ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                fictionet_interface_streams.tcp.TcpError.ConnectionIllegal, host)
            else
              let self1 ← Tcp.flush_row_reset tcpMem host row
              let generation ← self1.generation + 1#u64
              let (o2, row_mut_back) ← (rowOps).row_mut self1.rows row
              match o2 with
              | none =>
                let t := row_mut_back none
                ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                  fictionet_interface_streams.tcp.TcpError.InsufficientResources, { self1 with rows := t })
              | some c =>
                let (r, c1) ← user.Conn.open_active_on_device
                  tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst
                  tcpMem.coreconvertAsRefSelf_RunsSliceRunInst tcpMem.coreconvertAsMutSelf_RunsSliceRunInst
                  c { network := net, local_port := lport, remote_port := rport } now generation mtu
                match r with
                | core.result.Result.Ok _ =>
                  let t := row_mut_back (some c1)
                  ok (fictionet_interface_streams.tcp.TcpHostAnswer.Named { row, generation },
                    { self1 with rows := t, generation })
                | core.result.Result.Err e =>
                  let te ← tcp_error_of e
                  let t := row_mut_back (some c1)
                  ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te, { self1 with rows := t })
      else ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
        fictionet_interface_streams.tcp.TcpError.InsufficientResources, host)) :
      Result (fictionet_interface_streams.tcp.TcpHostAnswer × Host)) = ok (ans, next)) :
    ∃ out, ((do
      let b2 ← Tcp.row_reusable tcpMem { host with rows := other } row
      if b2 then
        let b3 ← Tcp.owed_matches_ends tcpMem { host with rows := other }
          { network := net, local_port := lport, remote_port := rport }
        if b3 then
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.InsufficientResources, { host with rows := other })
        else
          if TcpEffect.deviceMss net mtu = 0#u64 then
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
              fictionet_interface_streams.tcp.TcpError.InsufficientResources, { host with rows := other })
          else
            if lport = 0#u16 then
              ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                fictionet_interface_streams.tcp.TcpError.ConnectionIllegal, { host with rows := other })
            else
              let self1 ← Tcp.flush_row_reset tcpMem { host with rows := other } row
              let generation ← self1.generation + 1#u64
              let (o2, row_mut_back) ← (rowOps).row_mut self1.rows row
              match o2 with
              | none =>
                let t := row_mut_back none
                ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
                  fictionet_interface_streams.tcp.TcpError.InsufficientResources, { self1 with rows := t })
              | some c =>
                let (r, c1) ← user.Conn.open_active_on_device
                  tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst
                  tcpMem.coreconvertAsRefSelf_RunsSliceRunInst tcpMem.coreconvertAsMutSelf_RunsSliceRunInst
                  c { network := net, local_port := lport, remote_port := rport } now generation mtu
                match r with
                | core.result.Result.Ok _ =>
                  let t := row_mut_back (some c1)
                  ok (fictionet_interface_streams.tcp.TcpHostAnswer.Named { row, generation },
                    { self1 with rows := t, generation })
                | core.result.Result.Err e =>
                  let te ← tcp_error_of e
                  let t := row_mut_back (some c1)
                  ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused te, { self1 with rows := t })
      else ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
        fictionet_interface_streams.tcp.TcpError.InsufficientResources, { host with rows := other })) :
      Result (fictionet_interface_streams.tcp.TcpHostAnswer × Host)) = ok (ans, { next with rows := out }) ∧
    RowsAgree rowOps next.rows out ∧ next.too_big = host.too_big := by
  rw [tcp_row_reusable_rows same]
  obtain ⟨b2, hb2, hrun⟩ := Library.bind_ok_inv hrun
  rw [hb2, Std.bind_ok]
  by_cases hre : b2 = true
  · rw [ite_eq_left hre] at hrun ⊢
    have howed : Tcp.owed_matches_ends tcpMem { host with rows := other }
        { network := net, local_port := lport, remote_port := rport } =
        Tcp.owed_matches_ends tcpMem host
        { network := net, local_port := lport, remote_port := rport } := rfl
    rw [howed]
    obtain ⟨b3, hb3, hrun⟩ := Library.bind_ok_inv hrun
    rw [hb3, Std.bind_ok]
    by_cases hom : b3 = true
    · rw [ite_eq_left hom] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
      exact ⟨other, rfl, same, rfl⟩
    · rw [ite_eq_right hom] at hrun ⊢
      by_cases hzero : TcpEffect.deviceMss net mtu = 0#u64
      · rw [ite_eq_left hzero] at hrun ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
        exact ⟨other, rfl, same, rfl⟩
      · rw [ite_eq_right hzero] at hrun ⊢
        by_cases reserved : lport = 0#u16
        · rw [ite_eq_left reserved] at hrun ⊢
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
          exact ⟨other, rfl, same, rfl⟩
        rw [ite_eq_right reserved] at hrun ⊢
        obtain ⟨s1, hfl, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨r1, hfl', hag1, _⟩ := tcp_flush_row_reset_rows law same hfl
        have htb1 := tcp_flush_row_reset_too_big hfl
        rw [hfl', Std.bind_ok]
        obtain ⟨gen, hgen, hrun⟩ := Library.bind_ok_inv hrun
        dsimp only
        rw [hgen, Std.bind_ok]
        obtain ⟨val, putL, putR, brL, brR, hbk⟩ := hag1.borrow law row
        rw [brL, Std.bind_ok] at hrun
        rw [brR, Std.bind_ok]
        simp only [Std.uncurry_apply_pair] at hrun ⊢
        cases val with
        | none =>
          dsimp only at hrun ⊢
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
          exact ⟨putR none, rfl, hbk, htb1⟩
        | some c =>
          dsimp only at hrun ⊢
          obtain ⟨⟨r, c1⟩, hop, hrun⟩ := Library.bind_ok_inv hrun
          rw [hop, Std.bind_ok]
          simp only [Std.uncurry_apply_pair] at hrun ⊢
          cases r with
          | Ok _ =>
            dsimp only at hrun ⊢
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
            exact ⟨putR (some c1), rfl, hbk c1, htb1⟩
          | Err e =>
            dsimp only at hrun ⊢
            obtain ⟨te, hte, hrun⟩ := Library.bind_ok_inv hrun
            rw [hte, Std.bind_ok]
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
            exact ⟨putR (some c1), rfl, hbk c1, htb1⟩
  · rw [ite_eq_right hre] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    exact ⟨other, rfl, same, rfl⟩

theorem tcp_host_open_active_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {now : U64} {row : Usize}
    {lp rp : addresses.Address × U16} {mtu : U32}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.host_open_active tcpMem host now row lp rp mtu = ok (ans, next)) :
    ∃ out,
      Tcp.host_open_active tcpMem { host with rows := other } now row lp rp mtu =
        ok (ans, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out ∧
      next.too_big = host.too_big := by
  rcases lp with ⟨la, lport⟩
  rcases rp with ⟨ra, rport⟩
  rw [TcpEffect.Tcp.host_open_active_eq] at run ⊢
  dsimp only at run ⊢
  obtain ⟨o, hnet, run⟩ := Library.bind_ok_inv run
  rw [hnet, Std.bind_ok]
  cases o with
  | none =>
    dsimp only at run ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨other, rfl, same, rfl⟩
  | some net =>
    dsimp only at run ⊢
    obtain ⟨o1, hrow, run⟩ := Library.bind_ok_inv run
    have hrow' : (rowOps).row other row = ok o1 := (same.row row).symm.trans hrow
    rw [hrow', Std.bind_ok]
    by_cases hnone : core.option.Option.is_none o1 = true
    · rw [ite_eq_left hnone] at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨other, rfl, same, rfl⟩
    · rw [ite_eq_right hnone] at run ⊢
      obtain ⟨b1, hcf, run⟩ := Library.bind_ok_inv run
      rw [tcp_connect_conflicts_rows same hcf, Std.bind_ok]
      by_cases hconf : b1 = true
      · rw [ite_eq_left hconf] at run ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨other, rfl, same, rfl⟩
      · rw [ite_eq_right hconf] at run ⊢
        cases o1 with
        | none =>
          dsimp only at run ⊢
          exact tcp_host_open_active_body_rows law same run
        | some c =>
          dsimp only at run ⊢
          obtain ⟨⟨s, b2⟩, hst, run⟩ := Library.bind_ok_inv run
          rw [hst, Std.bind_ok]
          simp only [Std.uncurry_apply_pair] at run ⊢
          by_cases hlis : b2 = true
          · rw [ite_eq_left hlis] at run ⊢
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact ⟨other, rfl, same, rfl⟩
          · rw [ite_eq_right hlis] at run ⊢
            obtain ⟨o2, href, run⟩ := Library.bind_ok_inv run
            rw [href, Std.bind_ok]
            cases o2 with
            | none =>
              dsimp only at run ⊢
              exact tcp_host_open_active_body_rows law same run
            | some e =>
              dsimp only at run ⊢
              obtain ⟨te, hte, run⟩ := Library.bind_ok_inv run
              rw [hte, Std.bind_ok]
              obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
              exact ⟨other, rfl, same, rfl⟩

end TcpOpenRows

#print axioms tcp_step_clock_rows_too_big
#print axioms tcp_flush_row_reset_too_big
#print axioms tcp_named_mut_rows
#print axioms tcp_host_open_passive_rows
#print axioms tcp_host_open_active_rows

end StackGlue.Poll
