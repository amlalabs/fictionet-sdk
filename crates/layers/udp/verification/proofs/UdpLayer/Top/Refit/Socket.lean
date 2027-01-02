import UdpLayer.Lemmas.Matched
import UdpLayer.Top.ResolutionSameSends
import UdpLayer.Top.RowsOk
import UdpLayer.Top.UnboundRowStands

/-! # `Udp::refit` in the run of `rfc/udp`

`ResolutionCallRel.refit`: after it the layer stands for the same run with the sockets that `Sockets.Refits` allows. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpQueue
open Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {ledger : Ledger facts}
  {n slot : Usize} {s s' : Udp X M P R AD} {l h q tagged} {queues : memory.RowMemory M P} {o : QueueSlices} {done : Bool}

/-- The run with these sockets. -/
abbrev withSockets (q : RunWithResolution) (sockets : Sockets) : RunWithResolution :=
  { q with udp := { q.udp with sockets } }

/-- A socket bound to nothing gets the queues. -/
private theorem ResolutionCallRel.refit_done (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (reads : ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst queues.rx queues.tx o)
    (fit : o.Fit) {old : Socket M P} {back : Option (Socket M P) → R}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some old))
    (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows slot = ok (some old, back))
    (port : old.port = 0#u16) (idle : old.tx.len = 0#usize) {ledger' : Ledger facts} {l'}
    (held : ledger'.Holds l' h (withSockets q (q.udp.sockets.refit slot.val ⟨o.rxm.length, o.rxp.length⟩))) :
    ResolutionCallRel mem c ledger' n { s with rows := back (some (refitted old queues)) } l' h
      (withSockets q (q.udp.sockets.refit slot.val ⟨o.rxm.length, o.rxp.length⟩)) tagged := by
  have inside := rows.inside related.sim.count read
  have now := (rows.law.write _ _ _ _ write (refitted old queues)).rows
  obtain ⟨g, canonical, view⟩ := related.row_witness
  have was := view.1 slot old inside read
  have none_ : g slot.val = [] := by
    obtain ⟨_, _, _, tx⟩ := was.tx
    exact List.length_eq_zero_iff.mp (tx.sends.length_eq.symm.trans (tx.view.len.symm.trans (by rw [idle]; rfl)))
  have stands : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q.udp (Machines.Calls.ups h) slot
      (refitted old queues) [] :=
    .unbound (sock := { old with waiting := 0#usize, rx := queues.rx, tx := queues.tx }) reads
      ⟨fit.entries_half, fit.entries ▸ fit.entries_half⟩ ⟨fit.octets_half, fit.octets ▸ fit.octets_half⟩ port
      (by rw [was.handle, ite_eq_left port])
  have sends : RowsWithSends mem c { s with rows := back (some (refitted old queues)) }
      (withSockets q (q.udp.sockets.refit slot.val ⟨o.rxm.length, o.rxp.length⟩)).udp (Machines.Calls.ups h) n g := by
    refine ⟨fun i sock below at_i => ?_, fun i below at_i => ?_, view.2.2⟩ <;> rw [now] at at_i <;> split at at_i
    · next here =>
      obtain rfl := Option.some.inj (Library.ok_inj at_i)
      rw [here, none_]
      exact row_congr stands rfl rfl
    · exact row_congr (view.1 i sock below at_i) rfl rfl
    · cases Library.ok_inj at_i
    · exact view.2.1 i below at_i
  have bindings : EachSocket mem SameSocket s.rows (back (some (refitted old queues))) n :=
    .write rows .refl write ⟨rfl, rfl, rfl, rfl⟩
  refine .of_sends rows held ?_ related.agrees related.queueMap sends (fun i _ => canonical i)
    (fun entry member => (related.tagPresent entry member).1) fun i sock below at_i => ?_
  · refine sim_frame related.sim [.rows] [.sockets] (by sim_same) (by sim_kept) ?_
    sim_rest
    case count => exact bindings.count.trans related.sim.count
    case sockets =>
      refine related.sim.sockets.replaced read now fun {memory} is => ?_
      have unbound := is.port
      rw [ite_eq_left port] at unbound
      simpa only [← unbound] using SocketIs.of_fit (sock := refitted old queues) reads.cleared fit port
    case ports => exact fun p => (related.sim.ports p).trans bindings.bound.symm
    case apart => exact bindings.apart related.sim.apart
    case rows => exact ⟨g, sends⟩
    case boot => exact boot_replace related.sim.boot rfl slot old _ read now rfl rfl rfl rfl
    case waits => exact related.sim.waits.replaced read now fun _ => rfl
  · rw [now] at at_i
    split at at_i
    · next here =>
      obtain rfl := Option.some.inj (Library.ok_inj at_i)
      rw [here, List.map_eq_nil_iff.mp ((canonical slot).symm.trans none_)]
      exact .none_ stands.tx
    · exact related.waits i sock below at_i

/-- **`Udp::refit`** with queues of one size is what `rfc/udp` allows, and the layer stands for the run after it. -/
theorem ResolutionCallRel.refit (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (reads : ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst queues.rx queues.tx o)
    (matched : Matched mem queues) (does : Refitted mem s slot queues o done s') :
    ∃ sockets, q.udp.sockets.Refits (∃ sent ∈ q.udp.sending, sent.slot = slot.val) slot.val ⟨o.rxm.length, o.rxp.length⟩ done sockets ∧
      ∀ {ledger' : Ledger facts} {l'}, ledger'.Holds l' h (withSockets q sockets) →
        ResolutionCallRel mem c ledger' n s' l' h (withSockets q sockets) tagged := by
  cases does with
  | unfit unfit => exact ⟨_, .refused (.inr (.inl (matched.small reads unfit))), fun held => { related with held }⟩
  | absent _ read =>
    exact ⟨_, .refused (.inl fun ⟨_, there, _⟩ => nomatch (related.sim.sockets.none read).symm.trans there),
      fun held => { related with held }⟩
  | @busy old back _ read write busy =>
    refine ⟨_, .refused ?_, fun held => related.same_send_queues (.write rows read write rfl) held ?_ related.agrees rfl⟩
    · obtain ⟨memory, there, is⟩ := related.sim.sockets.socket read
      rcases busy with bound | waits
      · refine .inl fun ⟨_, there', free⟩ => ?_
        cases there.symm.trans there'
        rw [is.port, ite_eq_right bound] at free
        cases free
      · obtain ⟨g, _, view⟩ := related.row_witness
        have inside := rows.inside related.sim.count read
        have row := view.1 slot old inside read
        obtain ⟨_, _, _, tx⟩ := row.tx
        have some_ : 0 < (g slot.val).length := by
          rw [← tx.sends.length_eq, ← tx.view.len]
          exact Nat.pos_of_ne_zero fun zero => waits (UScalar.eq_of_val_eq zero)
        have here := List.getElem_mem some_
        exact .inr (.inr ⟨_, view.2.2.subset (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr inside, here⟩), row.slot _ here⟩)
    · have written := rows.law.write _ _ _ _ write old
      refine related.sim.same_rows (written.count.trans related.sim.count) fun i => ?_
      rw [written.rows]
      split
      · next here => rw [here, read]
      · rfl
  | done fit read write port idle =>
    obtain ⟨memory, there, is⟩ := related.sim.sockets.socket read
    exact ⟨_, .done ⟨memory, there, by rw [is.port, ite_eq_left port]⟩ fit.size,
      related.refit_done rows reads fit read write port idle⟩

end UdpLayerTop
