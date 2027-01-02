import UdpLayer.Top.Refit.Socket
import UdpLayer.Top.RowsGrownStands

/-! # New sockets in the run of `rfc/udp`

`ResolutionCallRel.grown`: with rows without memory after its own, the layer stands for the same run with as many
sockets more. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines.Storage (RowsGrown)
open Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {ledger : Ledger facts}
  {n : Usize} {s : Udp X M P R AD} {l h q tagged} {t : R} {added : List (Socket M P)}

theorem ResolutionCallRel.grown (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (grown : RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows t added)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (bare : ∀ row ∈ added, UnboundRow mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst ⟨0#usize, 0#usize⟩ row) (length : q.udp.sockets.length = n.val) :
    ∃ n' : Usize, n'.val = n.val + added.length ∧ ∀ {ledger' : Ledger facts} {l'},
      ledger'.Holds l' h (withSockets q (q.udp.sockets ++ .replicate added.length { datagrams := 0, octets := 0 })) →
      ResolutionCallRel mem c ledger' n' { s with rows := t } l' h
        (withSockets q (q.udp.sockets ++ .replicate added.length { datagrams := 0, octets := 0 })) tagged := by
  have sim := related.sim
  have count := sim.count
  obtain ⟨n', count', more, reads⟩ := grown n count
  refine ⟨n', more, fun held => ?_⟩
  have off : ∀ row ∈ added, row.port = 0#u16 ∧ row.bootstrap = .Off := fun row mem_ => (bare row mem_).off
  have bound := fun i row => grown.boundAt (i := i) (row := row) count count' off
  obtain ⟨g, canonical, view⟩ := related.row_witness
  have beyond {i : Usize} (past : n.val ≤ i.val) : pendingAtRow i tagged = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun packet mem_ =>
      Nat.not_lt.mpr past (related.tagPresent _ (mem_pendingAtRow.mp mem_)).1
  have empty {i : Usize} (past : n.val ≤ i.val) : g i.val = [] := by rw [canonical, beyond past]; rfl
  have fresh {i : Usize} (past : n.val ≤ i.val) {row : Socket M P} (new : row ∈ added) :
      Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q.udp
        (Machines.Calls.ups h) i row [] := (bare row new).row (Nat.zero_le _) (Nat.zero_le _) (sim.far i past)
  have sends : RowsWithSends mem c { s with rows := t }
      (withSockets q (q.udp.sockets ++ .replicate added.length { datagrams := 0, octets := 0 })).udp (Machines.Calls.ups h) n' g := by
    refine ⟨fun i row _ read => ?_, fun i _ read => ?_, ?_⟩
    · rcases grown.which count read with ⟨below, was⟩ | ⟨past, new⟩
      · exact row_congr (view.1 i row below was) rfl rfl
      · rw [empty past]
        exact row_congr (fresh past new) rfl rfl
    · by_cases below : i.val < n.val
      · rw [reads, ite_eq_left below] at read
        exact view.2.1 i below read
      · exact ⟨empty (Nat.le_of_not_lt below), sim.far i (Nat.le_of_not_lt below)⟩
    · have none_ : (List.range' n.val added.length).flatMap g = [] := by
        refine List.flatMap_eq_nil_iff.mpr fun i mem_ => ?_
        obtain ⟨past, below⟩ := List.mem_range'_1.mp mem_
        obtain ⟨j, rfl⟩ : ∃ j : Usize, j.val = i := ⟨Usize.ofNatCore i (by scalar_tac), by simp⟩
        exact empty past
      rw [more, List.range_eq_range', ← List.range'_append_1, List.flatMap_append, Nat.zero_add, none_, List.append_nil,
        ← List.range_eq_range']
      exact view.2.2
  refine .of_sends rows held ?_ related.agrees related.queueMap sends (fun i _ => canonical i)
    (fun entry mem_ => by have := (related.tagPresent entry mem_).1; omega) fun i row _ read => ?_
  · refine sim_frame sim [.rows] [.sockets, .count] (by sim_same) (by sim_kept) ?_
    sim_rest
    case count => exact count'
    case sockets => exact sim.sockets.grown grown count length fun row new => (bare row new).socketIs
    case ports => exact fun p => (sim.ports p).trans (by simp only [bound])
    case apart =>
      intro i j si sj hi hj ri rj bi bj
      have was := (bound i si).mp ⟨hi, ri, bi⟩
      have was' := (bound j sj).mp ⟨hj, rj, bj⟩
      exact sim.apart i j si sj was.lt was'.lt was.row was'.row bi bj
    case rows => exact ⟨g, sends⟩
    case far => exact fun i past => sim.far i (by omega)
    case boot => exact sim.boot.rows_grown grown count count' off
    case waits =>
      intro quiet i row _ read
      rcases grown.which count read with ⟨below, was⟩ | ⟨_, new⟩
      · exact sim.waits quiet i row below was
      · exact (bare row new).idle.1
  · rcases grown.which count read with ⟨below, was⟩ | ⟨past, new⟩
    · exact related.waits i row below was
    · rw [beyond past]
      exact .none_ (fresh past new).tx

end UdpLayerTop
