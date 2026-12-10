import FictionetLayerTcpCounted.Tcp_offer_reset
import TcpWork.Hosts.StepClockRows
import TcpWork.Keep.Rows

/-! # The steps of an offer that write no row's plan

`Tcp.step_clock`, `Tcp.queue_owed` and `Tcp.owe_with_ts` keep the table;
`Tcp.offer_reset` moves a row's owed reset onto the owed ring and writes the
row back, owing nothing more of it: the table keeps what a plan reads. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type _} {mem : memory.Memory M Bf Rn Rw Ow}

theorem Tcp.step_clock.keep {self : Tcp M Bf Rn Rw Ow} {now : Std.U64}
    {p : Std.U64 × Tcp M Bf Rn Rw Ow} {c : Nat} (h : (Tcp.step_clock mem self now).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows := by
  obtain ⟨e, s1⟩ := p
  exact TableKeeps.of_eq (Tcp.step_clock_rows mem self now e s1 c h)

theorem Tcp.queue_owed.keep {self : Tcp M Bf Rn Rw Ow} {owed : Owed}
    {p : Bool × Tcp M Bf Rn Rw Ow} {c : Nat} (h : (Tcp.queue_owed mem self owed).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows := by
  unfold Tcp.queue_owed at h
  run_walk h
  all_goals obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  all_goals exact TableKeeps.refl _

theorem Tcp.owe_with_ts.keep {self : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : Std.U8} {hop_limit : Option Std.U8} {ts_present : Bool} {ts_val ts_ecr : Std.U32}
    {out : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.owe_with_ts mem self ends reply tos hop_limit ts_present ts_val ts_ecr).run =
      ok (out, c)) :
    TableKeeps mem self.rows out.rows := by
  unfold Tcp.owe_with_ts at h
  run_walk h
  all_goals obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  all_goals keep_saturate
  all_goals first | exact TableKeeps.refl _ | assumption

variable (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem Tcp.offer_reset.keep {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64}
    {p : Option Std.Usize × Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.offer_reset mem self «at» now).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows := by
  unfold Tcp.offer_reset at h
  run_walk h
  all_goals obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  all_goals keep_saturate
  all_goals keep_states
  all_goals (try simp only [Prod.mk.injEq] at *)
  all_goals (try subst_vars)
  all_goals table_chain hRows
  all_goals (try simp only [Shrinks, openSpan] at *)
  all_goals omega

end fictionet_layer_tcp.Counted
