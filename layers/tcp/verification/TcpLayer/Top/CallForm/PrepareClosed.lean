import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.ClearDeferred

/-! # `prepare`, `unblocked` and `wake` of a host whose rows are all closed

Read through `choose_len` and `earliest_deferred`: `prepare` answers the owed
head that `choose_len` chose, `unblocked` clears a deferred owed reply, and
`wake` is `FAR` when there is no owed or deferred work and `FAR - 1` when the owed head
was deferred at the host's own clock.
-/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type}

/-- `prepare` answers the owed head `choose_len` chose for a reset. -/
theorem prepare_of_choose_len_reset {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {s y : Tcp M Bf Rn Rw Ow} {now : U64} {o : Owed}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (hclen : Tcp.choose_len mem s now = ok (some (owedLen o), y))
    (hreset : y.prepared = .Reset)
    (ho : Slice.index_usize (lw.view y.owed) y.owed_start = ok o)
    (hrq : send_of_owed o (owedLen o) = ok rq) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
      ok (some { len := owedLen o, requested := rq, least := 0#usize }, y) := by
  exact (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.reset hclen hreset (lw.as_ref _) ho hrq)

/-- With the owed head deferred at this time below the clock's ceiling, on a
host whose rows are all closed, `prepare` answers nothing. -/
theorem prepare_closed_held {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize) (now : U64)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (hpos : s.owed_len > 0#usize)
    (hdm : s.deferred_mask = DEFERRED_OWED)
    (hat : s.deferred_at =
      (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock))
    (hbelow : (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now
      else s.clock).val < seq.FAR.val - 1) :
    ∃ t',
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (none, { (if TcpLayerStepClock.clockAt now > s.clock then
            { s with clock := TcpLayerStepClock.clockAt now } else s) with
          rows := t', prepared := .Nothing }) ∧
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n t' ∧
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  obtain ⟨t', hclen, hcl', reads⟩ := choose_len_closed_owed_held hRows s n now hcl hpos hdm hat hbelow
  exact ⟨t', (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.quiet hclen), hcl', reads⟩

/-- `unblocked` clears a deferred owed reply. -/
theorem unblocked_owed {mem : memory.Memory M Bf Rn Rw Ow} (s : Tcp M Bf Rn Rw Ow)
    (hdm : s.deferred_mask = DEFERRED_OWED) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s =
      ok { s with deferred_mask := 0#u8, deferred_at := seq.FAR } := by
  have hne0 : (DEFERRED_OWED != 0#u8) = true := by rewrite [DEFERRED_OWED_eq]; decide
  have hmor : (DEFERRED_OWED &&& DEFERRED_ROWS) = 0#u8 := by
    rewrite [DEFERRED_OWED_eq, DEFERRED_ROWS_eq]; decide
  simp only [TcpEffect.Tcp.layer_unblocked_eq]
  simp only [TcpEffect.Tcp.clear_deferred_eq]
  simp [hdm, hne0, hmor, lift]

/-- With all rows closed and no owed or deferred work, `wake` answers `FAR`. -/
theorem wake_closed_idle {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (owed : s.owed_len = 0#usize) (deferred : s.deferred_mask = 0#u8) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok seq.FAR := by
  simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, owed, deferred,
    lift, Std.bind_ok, lt_irrefl, decide_false, Bool.false_and, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, closed.1]
  simpa only [TcpLayerHostWalks.walk, owed, deferred] using
    earliest_loop_closed hRows s n closed n.val 0#usize (by simp)

/-- With a reply owed and deferred at the host's own clock, on a host whose
rows are all closed, `wake` is `FAR - 1`. -/
theorem wake_closed_held {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (hpos : s.owed_len > 0#usize)
    (hdm : s.deferred_mask = DEFERRED_OWED)
    (hclk : s.clock = s.deferred_at) :
    ∃ w, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok w ∧
      w.val = seq.FAR.val - 1 := by
  have hmoo : (DEFERRED_OWED &&& DEFERRED_OWED) = DEFERRED_OWED := by
    rewrite [DEFERRED_OWED_eq]; decide
  have hne0 : (DEFERRED_OWED != 0#u8) = true := by rewrite [DEFERRED_OWED_eq]; decide
  have hne0' : ¬ (DEFERRED_OWED = 0#u8) := by rewrite [DEFERRED_OWED_eq]; decide
  obtain ⟨w, hw_ed, hw_val⟩ :=
    earliest_deferred_closed hRows s n hcl hpos hdm _ (lw.as_ref s.owed)
  refine ⟨w, ?_, hw_val hclk⟩
  simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
  simp only [hdm, hmoo, hne0, hne0', decide_false, lift, bind_ok, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hw_ed]

end TcpLayerTop
