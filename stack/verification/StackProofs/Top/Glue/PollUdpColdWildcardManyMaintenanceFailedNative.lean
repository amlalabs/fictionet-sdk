import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFrame
import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Effect.Unsendable

/-! # Native UDP `failed_v6`, read back from the returned state

`udp_failed_v6_marks`: the call marks every socket, then runs `queue_failed_v6`.
`udp_queue_failed_v6_first`: that scan takes the first failed row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpFailedNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev uRowsFn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem udp_failed_v6_marks {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsFn mem))
    {s next : UdpState} {n : Usize} {now : U64} {token : U128}
    (count : (uRowsFn mem).count s.rows = ok n)
    (run : (UdpLayer mem).failed_v6 s now token = ok next) :
    ∃ after, UdpEverySocket mem (markResolutionFailed token) s.rows after ∧
      Udp.queue_failed_v6 mem { s with rows := after } = ok next := by
  obtain ⟨after, read, count', same_⟩ := failed_resolution_effect mem rows s now token n count
  refine ⟨after, ⟨count'.trans count.symm, fun i => ?_⟩, same_.symm.trans run⟩
  by_cases inside : i.val < n.val
  · exact read i inside
  · have out := Nat.le_of_not_gt inside
    rw [rows.past after n i count' out, rows.past s.rows n i count out, Std.bind_ok, Option.map_none]

private theorem scan_first {mem : memory.Memory UM U P Rows Addr} (s : UdpState) (n : Usize) :
    ∀ (k : Nat) (at_ : Usize) (out : Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
        Option fictionet_interface_datagrams.SendRefusal × Usize × Std.Array U8 32#usize × U64 × U64 ×
        BootstrapMode UM × Option fictionet_interface_datagrams.TooBig ×
        fictionet_layer_udp.memory.Config),
      n.val - at_.val = k →
      Udp.queue_failed_v6_loop mem s.rows s.turn s.chosen s.source4 s.source6 s.addresses
        s.size4_max s.size6_max none s.send_error_at s.ephemeral_key s.ephemeral_binds
        s.deferred_at s.bootstrap s.too_big s.config n at_ = ok out →
      out.2.2.2.2.2.2.2.2.1 ≠ none →
      ∀ j sk, at_.val ≤ j.val → j.val < out.2.2.2.2.2.2.2.2.2.1.val →
        (uRowsFn mem).row s.rows j = ok (some sk) → sk.tx.len ≠ 0#usize → sk.wait_v6 ≠ .Failed := by
  intro k
  induction k with
  | zero =>
    intro at_ out left run owed
    have stop : ¬ at_ < n := by scalar_tac
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_right stop] at run
    obtain rfl := Library.ok_inj run
    exact (owed rfl).elim
  | succ k ih =>
    intro at_ out left run owed j sk lower upper read nonempty
    have inside : at_ < n := by scalar_tac
    obtain ⟨at1, added, value⟩ := usize_succ at_ n (by scalar_tac)
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_left inside] at run
    obtain ⟨place, here, run⟩ := Library.bind_ok_inv run
    have later : at_ ≠ j → at1.val ≤ j.val := fun ne => by
      have : at_.val ≠ j.val := fun e => ne (UScalar.eq_of_val_eq e)
      omega
    cases place with
    | none =>
      simp only [added, Std.bind_ok] at run
      by_cases eq : at_ = j
      · subst eq; rw [read] at here; cases Library.ok_inj here
      · exact ih at1 out (by omega) run owed j sk (later eq) upper read nonempty
    | some sock =>
      cases wait : sock.wait_v6 with
      | None | Resolving _ =>
        simp only [wait, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, added] at run
        by_cases eq : at_ = j
        · subst eq
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans here))
          rw [wait]; intro impossible; cases impossible
        · exact ih at1 out (by omega) run owed j sk (later eq) upper read nonempty
      | Failed =>
        simp only [wait, Std.bind_ok, ↓reduceIte] at run
        by_cases empty : sock.tx.len = 0#usize
        · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, added,
            Std.bind_ok] at run
          by_cases eq : at_ = j
          · subst eq
            obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans here))
            exact (nonempty empty).elim
          · exact ih at1 out (by omega) run owed j sk (later eq) upper read nonempty
        · simp only [bne_iff_ne.mpr empty, ↓reduceIte] at run
          obtain ⟨popped, _, run⟩ := Library.bind_ok_inv run
          obtain rfl := Library.ok_inj run
          dsimp only at upper
          omega

/-- When the scan fills the empty `send_error` slot, no row before the one it
names had a failed head. -/
theorem udp_queue_failed_v6_first {mem : memory.Memory UM U P Rows Addr} {s next : UdpState}
    {n : Usize} (count : (uRowsFn mem).count s.rows = ok n) (free : s.send_error = none)
    (run : Udp.queue_failed_v6 mem s = ok next) (owed : next.send_error ≠ none)
    {j : Usize} {sk : Socket U P} (earlier : j.val < next.send_error_at.val)
    (read : (uRowsFn mem).row s.rows j = ok (some sk)) (nonempty : sk.tx.len ≠ 0#usize) :
    sk.wait_v6 ≠ .Failed := by
  unfold Udp.queue_failed_v6 at run
  simp only [free, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    count, Std.bind_ok] at run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact scan_first s n _ 0#usize out rfl loop owed j sk (by simp) earlier read nonempty

end UdpFailedNative

#print axioms udp_failed_v6_marks
#print axioms udp_queue_failed_v6_first

end StackGlue.Poll
