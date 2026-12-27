import StackProofs.Top.Glue.PollPublicTcpLifecycleOpenRows
import TcpLayer.Effect.Tcp.HostCall

/-! # Row-agreement replay for `fictionet_layer_tcp.Tcp.host_call`

Combines `tcp_host_open_passive_rows` and `tcp_host_open_active_rows` with the
seven remaining `Tcp.host_call` arms (`SendWritten`, `ReceiveRead`, `Close`,
`Release`, `Abort`, `Status`, `Set`), preserving `RowsAgree` and `too_big`
using only `RowsLawful`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section TcpHostCallRows

variable {M B G C O : Type} {tcpMem : memory.Memory M B G C O}

local notation "rowOps" => tcpMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Host" => fictionet_layer_tcp.Tcp M B G C O

/-- Every `Tcp.host_call` branch preserves `RowsAgree` and `too_big`, replaying
identically across row-agreeing tables using only `RowsLawful`. -/
theorem tcp_host_call_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} {now : U64}
    {call : fictionet_interface_streams.tcp.TcpHostCall}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (same : RowsAgree rowOps host.rows other)
    (run : Tcp.host_call tcpMem host now call = ok (ans, next)) :
    ∃ out,
      Tcp.host_call tcpMem { host with rows := other } now call =
        ok (ans, { next with rows := out }) ∧
      RowsAgree rowOps next.rows out ∧
      next.too_big = host.too_big := by
  rw [TcpEffect.Tcp.host_call_eq] at run ⊢
  obtain ⟨⟨now1, s1⟩, hclk, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨hclk', hr1, htb1⟩ := tcp_step_clock_rows_too_big (other := other) hclk
  rw [hclk', Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  have same1 : RowsAgree rowOps s1.rows other := hr1.symm ▸ same
  cases call with
  | OpenActive row la lp ra rp =>
    obtain ⟨out, h, ha, htb⟩ := tcp_host_open_active_rows law same1 run
    exact ⟨out, h, ha, htb.trans htb1⟩
  | OpenPassive row lp bound =>
    obtain ⟨out, h, ha, htb⟩ := tcp_host_open_passive_rows law same1 run
    exact ⟨out, h, ha, htb.trans htb1⟩
  | SendWritten nm count urgent =>
    unfold Tcp.host_send at run ⊢
    dsimp only at run ⊢
    obtain ⟨val, putL, putR, brL, brR, hbk⟩ := same1.borrow law nm.row
    rw [brL, Std.bind_ok] at run
    rw [brR, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases val with
    | none =>
      dsimp only at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨putR none, rfl, hbk, htb1⟩
    | some rw0 =>
      dsimp only at run ⊢
      obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
      rw [hb, Std.bind_ok]
      by_cases hm : b = true
      · rw [ite_eq_left hm] at run ⊢
        obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨r, c⟩, hsu, run⟩ := Library.bind_ok_inv run
        rw [hi, Std.bind_ok, hsu, Std.bind_ok]
        simp only [Std.uncurry_apply_pair] at run ⊢
        cases r with
        | Ok _ =>
          dsimp only at run ⊢
          obtain ⟨_, marked, run⟩ := Library.bind_ok_inv run
          rw [marked, Std.bind_ok]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some c), rfl, hbk c, htb1⟩
        | Err e =>
          dsimp only at run ⊢
          obtain ⟨te, hte, run⟩ := Library.bind_ok_inv run
          rw [hte, Std.bind_ok]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some c), rfl, hbk c, htb1⟩
      · rw [ite_eq_right hm] at run ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨putR (some rw0), rfl, hbk rw0, htb1⟩
  | ReceiveRead nm count =>
    unfold Tcp.host_receive at run ⊢
    dsimp only at run ⊢
    obtain ⟨val, putL, putR, brL, brR, hbk⟩ := same1.borrow law nm.row
    rw [brL, Std.bind_ok] at run
    rw [brR, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases val with
    | none =>
      dsimp only at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨putR none, rfl, hbk, htb1⟩
    | some rw0 =>
      dsimp only at run ⊢
      obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
      rw [hb, Std.bind_ok]
      by_cases hm : b = true
      · rw [ite_eq_left hm] at run ⊢
        obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
        obtain ⟨r, hrec, run⟩ := Library.bind_ok_inv run
        rw [hi, Std.bind_ok, hrec, Std.bind_ok]
        cases r with
        | none =>
          dsimp only at run ⊢
          obtain ⟨n, hn, run⟩ := Library.bind_ok_inv run
          obtain ⟨rw1, hcon, run⟩ := Library.bind_ok_inv run
          rw [hn, Std.bind_ok, hcon, Std.bind_ok]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some rw1), rfl, hbk rw1, htb1⟩
        | some e =>
          dsimp only at run ⊢
          obtain ⟨te, hte, run⟩ := Library.bind_ok_inv run
          rw [hte, Std.bind_ok]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some { rw0 with now := i }), rfl, hbk _, htb1⟩
      · rw [ite_eq_right hm] at run ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨putR (some rw0), rfl, hbk rw0, htb1⟩
  | Close nm =>
    unfold Tcp.host_close at run ⊢
    dsimp only at run ⊢
    obtain ⟨val, putL, putR, brL, brR, hbk⟩ := same1.borrow law nm.row
    rw [brL, Std.bind_ok] at run
    rw [brR, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases val with
    | none =>
      dsimp only at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨putR none, rfl, hbk, htb1⟩
    | some rw0 =>
      dsimp only at run ⊢
      obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
      rw [hb, Std.bind_ok]
      by_cases hm : b = true
      · rw [ite_eq_left hm] at run ⊢
        obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨res, rw1⟩, hcl, run⟩ := Library.bind_ok_inv run
        obtain ⟨b1, hb1, run⟩ := Library.bind_ok_inv run
        rw [hi, Std.bind_ok, hcl, Std.bind_ok]
        simp only [Std.uncurry_apply_pair] at run ⊢
        rw [hb1, Std.bind_ok]
        cases res with
        | Ok _ =>
          dsimp only at run ⊢
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some rw1), rfl, hbk rw1, htb1⟩
        | Err e =>
          dsimp only at run ⊢
          obtain ⟨te, hte, run⟩ := Library.bind_ok_inv run
          rw [hte, Std.bind_ok]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some rw1), rfl, hbk rw1, htb1⟩
      · rw [ite_eq_right hm] at run ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨putR (some rw0), rfl, hbk rw0, htb1⟩
  | Release nm =>
    dsimp only at run ⊢
    rw [TcpEffect.Tcp.host_release_eq] at run ⊢
    obtain ⟨val, backL, backR, hnmL, hnmR, hbk⟩ := tcp_named_mut_rows law same1
    rw [hnmL, Std.bind_ok] at run
    rw [hnmR, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases val with
    | none =>
      dsimp only at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨hL, hR, hag⟩ := hbk none
      refine ⟨(backR none).rows, ?_, hag, ?_⟩
      · rw [hR, hL]
      · rw [hL]; exact htb1
    | some rw0 =>
      dsimp only at run ⊢
      obtain ⟨rw1, hrel, run⟩ := Library.bind_ok_inv run
      rw [hrel, Std.bind_ok]
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨hL, hR, hag⟩ := hbk rw1
      refine ⟨(backR (some rw1)).rows, ?_, hag, ?_⟩
      · rw [hR, hL]
      · rw [hL]; exact htb1
  | Abort nm =>
    unfold Tcp.host_abort at run ⊢
    dsimp only at run ⊢
    obtain ⟨val, putL, putR, brL, brR, hbk⟩ := same1.borrow law nm.row
    rw [brL, Std.bind_ok] at run
    rw [brR, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases val with
    | none =>
      dsimp only at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨putR none, rfl, hbk, htb1⟩
    | some rw0 =>
      dsimp only at run ⊢
      obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
      rw [hb, Std.bind_ok]
      by_cases hm : b = true
      · rw [ite_eq_left hm] at run ⊢
        obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
        obtain ⟨b1, hb1, run⟩ := Library.bind_ok_inv run
        obtain ⟨rw1, hrw1, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨res, rw2⟩, hab, run⟩ := Library.bind_ok_inv run
        obtain ⟨b2, hb2, run⟩ := Library.bind_ok_inv run
        rw [hi, Std.bind_ok, hb1, Std.bind_ok, hrw1, Std.bind_ok, hab, Std.bind_ok]
        simp only [Std.uncurry_apply_pair] at run ⊢
        rw [hb2, Std.bind_ok]
        cases res with
        | Ok _ =>
          dsimp only at run ⊢
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some rw2), rfl, hbk rw2, htb1⟩
        | Err e =>
          dsimp only at run ⊢
          obtain ⟨te, hte, run⟩ := Library.bind_ok_inv run
          rw [hte, Std.bind_ok]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some rw2), rfl, hbk rw2, htb1⟩
      · rw [ite_eq_right hm] at run ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨putR (some rw0), rfl, hbk rw0, htb1⟩
  | Status nm =>
    dsimp only at run ⊢
    obtain ⟨tha, hst, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    have hst' : Tcp.host_status tcpMem { s1 with rows := other } nm = ok tha := by
      unfold Tcp.host_status at hst ⊢
      dsimp only
      rw [← same1.row nm.row]
      exact hst
    rw [hst', Std.bind_ok]
    exact ⟨other, rfl, same1, htb1⟩
  | Set nm setting =>
    unfold Tcp.host_set at run ⊢
    dsimp only at run ⊢
    obtain ⟨val, putL, putR, brL, brR, hbk⟩ := same1.borrow law nm.row
    rw [brL, Std.bind_ok] at run
    rw [brR, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases val with
    | none =>
      dsimp only at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨putR none, rfl, hbk, htb1⟩
    | some rw0 =>
      dsimp only at run ⊢
      obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
      obtain ⟨b1, hb1, run⟩ := Library.bind_ok_inv run
      rw [hb, Std.bind_ok, hb1, Std.bind_ok]
      by_cases hskip : (b || decide (¬ b1 = true)) = true
      · rw [ite_eq_left hskip] at run ⊢
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨putR (some rw0), rfl, hbk rw0, htb1⟩
      · rw [ite_eq_right hskip] at run ⊢
        obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
        obtain ⟨rw1, hap, run⟩ := Library.bind_ok_inv run
        obtain ⟨b2, hb2, run⟩ := Library.bind_ok_inv run
        rw [hi, Std.bind_ok, hap, Std.bind_ok, hb2, Std.bind_ok]
        by_cases hts : b2 = true
        · rw [ite_eq_left hts] at run ⊢
          obtain ⟨i1, hi1, run⟩ := Library.bind_ok_inv run
          rw [hi1, Std.bind_ok]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some _), rfl, hbk _, htb1⟩
        · rw [ite_eq_right hts] at run ⊢
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨putR (some rw1), rfl, hbk rw1, htb1⟩

end TcpHostCallRows

#print axioms tcp_host_call_rows

end StackGlue.Poll
