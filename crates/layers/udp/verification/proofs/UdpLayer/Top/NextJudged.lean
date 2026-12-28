import UdpLayer.Lemmas.Memory
import UdpLayer.Top.TableReads

/-! # The datagram a socket sends next is judged

From any table that reads back, `pull` and `prepare` read the datagram of the socket whose turn it is,
whether it goes from the unspecified address, and whether it can go now. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {n i : Usize} {s : Udp X M P R AD}

/-- A datagram that can go fits a UDP datagram with its header. -/
theorem next_judged (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (table : TableReads mem n s)
    (queued : QueuedAt mem s.rows n i) :
    ∃ m unspecified can, Udp.first mem s i = ok (some m) ∧ unspecified_source mem m s.bootstrap = ok unspecified ∧
      CanGo mem s m can ∧ (can = true → m.len.val + 8 ≤ Udp.maxLength) := by
  obtain ⟨inside, sock, read, more⟩ := queued
  obtain ⟨es, met, pay, view⟩ := table.views i sock inside read
  have here : sock.waiting.val < es.length := view.len ▸ more
  have first : Udp.first mem s i = ok (some es[sock.waiting.val]) :=
    (first_effect mem _ _ _).mpr (.socket read (by rw [at_view _ _ _ _ view, List.getElem?_eq_getElem here]))
  generalize es[sock.waiting.val] = m at first
  obtain ⟨boot, mode, at_⟩ := table.bootstrap
  have unspecified : unspecified_source mem m s.bootstrap = ok (unspecOf m.entry && acquiringOf boot) := by
    rw [← UdpLayerMemory.with_boot mem mode]; exact unspecified_source_spec mem boot m s.bootstrap at_
  obtain ⟨_, fit, small⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
  cases which : unspecOf m.entry && acquiringOf boot with
  | true =>
    obtain ⟨can, run, goes⟩ := sendable_unspecified_spec mem boot s at_ m n table.count fun j =>
      let ⟨o, _, acc⟩ := laws.law.agree s.rows j; ⟨o, acc.row⟩
    rw [UdpLayerMemory.with_boot mem mode] at run
    exact ⟨m, true, can, first, unspecified.trans (by rw [which]), .acquiring (unspecified.trans (by rw [which])) run,
      fun yes => small (Library.ok_inj (fit.symm.trans (goes.mp yes).2.2))⟩
  | false =>
    obtain ⟨can, run, goes⟩ := sendable_spec mem s m
    exact ⟨m, false, can, first, unspecified.trans (by rw [which]), .sourced (unspecified.trans (by rw [which])) run,
      fun yes => small (Library.ok_inj (fit.symm.trans (goes.mp yes).2))⟩

end UdpLayerTop
