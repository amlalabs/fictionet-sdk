import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Inv.Sim.Frame

/-! # Deferring and unblocking keep `Sim`

`deferred_sim`: `Layer.deferred` marks the chosen socket deferred at `now` and
advances `turn`; `unblocked_sim`: `Layer.unblocked` clears every deferral.
Both keep `Sim` with no change to `rfc/udp`'s state. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `Layer.deferred` marks the chosen socket deferred at `now` (when `chosen < count`
and `now < U64.MAX`) and advances `turn`, preserving `Sim` with no RFC change. -/
theorem deferred_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) :
    ∃ s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
        mem s now = ok s' ∧
      Sim mem c s' q ups n := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Udp.deferred_chosen
  simp only [hs.count, bind_ok]
  by_cases hcond : ((s.chosen < n) && (now < core.num.U64.MAX)) = true
  · simp only [hcond, ↓reduceIte]
    have hlt : s.chosen.val < n.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact hcond.1
    obtain ⟨next, hnext, -⟩ := usize_succ s.chosen n hlt
    obtain ⟨o, back, hrowAt⟩ := hRows.law.agree s.rows s.chosen
    have hro := hrowAt.row
    have hrm := hrowAt.row_mut
    rcases o with _ | sock
    · have hback := hRows.none_back s.rows s.chosen back hrm
      by_cases hnl : next < n
      · refine ⟨{ s with turn := next, chosen := core.num.Usize.MAX, deferred_at := now }, ?_,
          (by
            refine sim_frame hs [.turn, .chosen, .deferredAt] [] (by sim_same) (by sim_kept) ?_
            sim_rest)⟩
        simp [hrm, hback, hnext, hnl]; intro h; scalar_tac
      · refine ⟨{ s with turn := 0#usize, chosen := core.num.Usize.MAX, deferred_at := now }, ?_,
          (by
            refine sim_frame hs [.turn, .chosen, .deferredAt] [] (by sim_same) (by sim_kept) ?_
            sim_rest)⟩
        simp [hrm, hback, hnext, hnl]; intro h; scalar_tac
    · set sock1 : Socket M P := { sock with deferred := true } with hsock1
      have hwrit := hRows.law.write s.rows s.chosen sock back hrm sock1
      have hcnt1 := hwrit.count
      have hrow1 := hwrit.rows
      have hslots1 : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst (back (some sock1)) =
          Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows :=
        udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hro hrm
      set s_next : Udp X M P R AD :=
        { s with
          rows := back (some sock1)
          turn := if next < n then next else 0#usize
          chosen := core.num.Usize.MAX
          deferred_at := now } with hs_next
      have hsim_rows : Sim mem c s_next q ups n := by
        obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        refine sim_frame hs [.rows, .turn, .chosen, .deferredAt] [] (by sim_same) (by sim_kept) ?_
        sim_rest
        case count => exact by rw [hcnt1, hs.count]
        case slots => exact by rw [hslots1, hs.slots]
        case ports =>
          intro p
          rw [hs.ports p]
          constructor
          · rintro ⟨i, s0, hbi, hp⟩
            have hi := hbi.lt
            have hri := hbi.row
            have hp0 := hbi.bound
            by_cases e : i = s.chosen
            · subst e
              rw [hro, Result.ok.injEq, Option.some.injEq] at hri; subst hri
              exact ⟨s.chosen, sock1, { lt := hi, row := (by rw [hrow1]; simp), bound := hp0 }, hp⟩
            · exact ⟨i, s0, { lt := hi, row := (by rw [hrow1]; simp [e, hri]), bound := hp0 }, hp⟩
          · rintro ⟨i, s', hbi, hp⟩
            have hi := hbi.lt
            have hri' := hbi.row
            have hp0 := hbi.bound
            rw [hrow1] at hri'
            by_cases e : i = s.chosen
            · subst e
              simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hri'; subst hri'
              exact ⟨s.chosen, sock, { lt := hi, row := hro, bound := hp0 }, hp⟩
            · simp only [e, ↓reduceIte] at hri'
              exact ⟨i, s', { lt := hi, row := hri', bound := hp0 }, hp⟩
        case apart =>
          intro i j si sj hi hj hsi hsj hpi hpj hij
          rw [hrow1] at hsi hsj
          by_cases ei : i = s.chosen <;> by_cases ej : j = s.chosen
          · exact absurd (ei.trans ej.symm) hij
          · subst ei
            simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
            simp only [ej, ↓reduceIte] at hsj
            exact hs.apart s.chosen j sock sj hi hj hro hsj hpi hpj hij
          · subst ej
            simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
            simp only [ei, ↓reduceIte] at hsi
            exact hs.apart i s.chosen si sock hi hj hsi hro hpi hpj hij
          · simp only [ei, ej, ↓reduceIte] at hsi hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
        case rows =>
          refine ⟨g, fun i s' hi hsi => ?_, fun i hi hni => ?_, hperm⟩
          · rw [hrow1] at hsi
            by_cases e : i = s.chosen
            · subst e
              simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
              exact row_deferred_congr (hg s.chosen sock hi hro) true
            · simp only [e, ↓reduceIte] at hsi
              exact hg i s' hi hsi
          · rw [hrow1] at hni
            by_cases e : i = s.chosen
            · subst e; simp at hni
            · simp only [e, ↓reduceIte] at hni
              exact hgn i hi hni
        case boot => exact boot_replace hs.boot rfl s.chosen sock sock1 hro hrow1 rfl rfl rfl rfl
      refine ⟨s_next, ?_, hsim_rows⟩
      by_cases hnl : next < n
      · simp [hrm, hnext, hnl, hsock1, hs_next]; intro h; scalar_tac
      · simp [hrm, hnext, hnl, hsock1, hs_next]; intro h; scalar_tac
  · simp only [hcond, ↓reduceIte]
    exact ⟨{ s with chosen := core.num.Usize.MAX }, rfl,
      (by
        refine sim_frame hs [.chosen] [] (by sim_same) (by sim_kept) ?_
        sim_rest)⟩

/-- `Layer.unblocked` clears all deferrals when `deferred_at ≠ U64.MAX` and is a
no-op otherwise, preserving `Sim` with no RFC state change. -/
theorem unblocked_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) :
    ∃ s',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        mem s = ok s' ∧
      Sim mem c s' q ups n := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases hdef : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [hdef], hs⟩
  · obtain ⟨s', hcd⟩ := clear_deferred_spec mem hRows hs
    have hclr := hcd.clear
    have hsim' := hcd.sim
    exact ⟨s', by simp [hdef, hclr], hsim'⟩

end UdpLayerSim
