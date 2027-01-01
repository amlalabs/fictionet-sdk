import TcpLayer.Lemmas.NoHangs.MssLeft
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen
import TcpLayer.Lemmas.Timers.Row.Deferred.PrepareRowDeferredFacts
import TcpLayer.Lemmas.Timers.Chosen

/-! # `deferred` keeps `mssLeft`

`deferred_mssLeft_le`: `Tcp::deferred_chosen` (lib.rs) on a chosen reset keeps
the rows (`deferred_chosen_reset_frame`); on a chosen row it writes back that
row with its retransmission timer armed (`arm_deferred_first`) and its
deferral mark set (`deferRow`), its state and send MSS kept. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerTopTimersChosen (deferRow)
open TcpLayerStepClock (effNow stepped_eq)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `deferred` keeps every row's send MSS and connects no row. -/
theorem deferred_mssLeft_le {s s₁ s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hmove : (tcpTakes mem).LayerInst.deferred s₁ now = ok s') :
    mssLeft mem s' ≤ mssLeft mem s₁ := by
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  obtain ⟨_, _, chosen, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s₁ now
    (some len) count hcnt rel.clock_inv.clock_lt_far hcl
  change Tcp.deferred_chosen mem s₁ now = ok s' at hmove
  rw [mssLeft_eq, mssLeft_eq]
  rcases chosen len rfl with hreset | ⟨ridx, _, hp, _⟩
  · obtain ⟨hrows, -, -⟩ :=
      TcpLayerTopTimersChosen.deferred_chosen_reset_frame mem s₁ now hreset hmove
    unfold mssBudget
    rw [hrows]
  · obtain ⟨_, c, ⟨n, hcnt1, hlt, hc⟩, _, _, _, _⟩ :=
      TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts rel.toRel hprep hp
    obtain ⟨armed, arm, armFields⟩ := TcpEffect.arm_deferred_first_cases
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c s₁.built.plan (effNow s₁ now)
    obtain ⟨t', turn', hdef_eq, hcnt', _, hread⟩ :=
      TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows s₁ now ridx c armed n hp hcnt1 hlt
        hc arm
    rw [hdef_eq, stepped_eq, ok.injEq] at hmove
    have hs'rows : s'.rows = t' := by rw [← hmove]
    have hcnt's : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n := by
      rw [hs'rows]; exact hcnt'
    have hread_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows ridx =
        ok (some (deferRow armed)) := by rw [hs'rows, hread]; simp
    have hother : ∀ j, j ≠ ridx →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows j := fun j hj => by
      rw [hs'rows, hread]; simp [hj]
    have hmss : rowMssBudget (deferRow armed) = rowMssBudget c := by
      rcases armFields with rfl | ⟨_, rfl⟩ <;> rfl
    have upd := mssBudget_update mem hcnt1 hcnt's hlt hc hread_at hother
    omega

end TcpLayerNoHangs
