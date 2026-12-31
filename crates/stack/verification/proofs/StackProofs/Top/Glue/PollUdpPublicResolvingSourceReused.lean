import StackProofs.Top.Glue.PollUdpPublicTableSockets
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry

/-! # The public source history over a table whose free places were reused

Nothing was queued on such a row, no port was bound to it, and the same holds now. `rfc/udp` has the sizes of the new
queues, and one more socket for each new row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue StackEffect Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- On an idle row nothing is queued. -/
private theorem PublicSourceRow.idle {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {q : Udp.Host.Run}
    {ups : List Up'} {entries : List PublicSourceEntry} {i : Usize} {sock : Socket U P}
    {pending : List Udp.Host.PendingSend} (row : PublicSourceRow mem c q ups entries i sock pending)
    (idle : sock.tx.len = 0#usize) : pending = [] ∧ ∀ e ∈ entries, e.slot ≠ i := by
  obtain ⟨es, met, pay, tx⟩ := row.tx
  obtain rfl : es = [] := List.eq_nil_of_length_eq_zero (tx.view.len.symm.trans (congrArg _ idle))
  refine ⟨List.forall₂_nil_left_iff.mp tx.ordinary, fun e mem here => ?_⟩
  obtain ⟨_, there, _⟩ := tx.tracked e mem here
  cases there

variable {before after : Udp UM U P Rows Addr} {n : Usize} {c : Cfg} {q : Udp.Host.RunWithResolution} {ups : List Up'}
  {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
  {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}

theorem PublicSourceBody.reused (laws : RowsLawful (udpRowsOf udp))
    (b : PublicSourceBody (udpMemOf udp) c before q ups n tagged entries refusal)
    (reused : UdpLayerReused udp before after) {n' : Usize} (count : (udpRowsOf udp).count after.rows = ok n')
    (more : n.val ≤ n'.val) {sockets : Udp.Host.Sockets} (are : SocketsAre (udpMemOf udp) after.rows sockets)
    (all : sockets.length = n'.val) :
    PublicSourceBody (udpMemOf udp) c after { q with udp := { q.udp with sockets } } ups n' tagged entries refusal := by
  have inside {i row} := (rows_ok laws).inside (i := i) (sock := row) b.count
  have was {i next} := reused.was laws b.sockets b.all (i := i) (next := next)
  have live {i : Usize} (there : ∃ row, (udpRowsOf udp).row before.rows i = ok (some row)) :
      ∃ row, (udpRowsOf udp).row after.rows i = ok (some row) :=
    there.elim fun row read => (reused.some_ i row read).imp fun _ => And.left
  have bound {i next} (read : (udpRowsOf udp).row after.rows i = ok (some next)) (port : next.port ≠ 0#u16) :
      ∃ old deferred, (udpRowsOf udp).row before.rows i = ok (some old) ∧ next = { old with waiting := deferred } := by
    cases was read with
    | kept was is => exact ⟨_, _, was, is⟩
    | refit _ _ refit => exact absurd refit.off.1 port
    | new _ bare => exact absurd bare.choose_spec.2.off.1 port
  have named {i old} (read : (udpRowsOf udp).row before.rows i = ok (some old)) (port : old.port ≠ 0#u16) :
      ∃ deferred, (udpRowsOf udp).row after.rows i = ok (some { old with waiting := deferred }) := by
    obtain ⟨next, now, one⟩ := reused.some_ i old read
    cases one with
    | «same» => exact ⟨old.waiting, now⟩
    | settled => exact ⟨_, now⟩
    | refit _ _ refit => exact absurd refit.port port
  have quiet {i : Usize} (past : n.val ≤ i.val) : pendingAtRow i tagged = [] ∧ ∀ e ∈ entries, e.slot ≠ i := by
    refine ⟨List.filterMap_eq_nil_iff.mpr fun e mem => ite_eq_right fun here => ?_, fun e mem here => ?_⟩
    · have := (b.tagPresent e mem).1
      rw [here] at this
      omega
    · have := (b.present e mem).1
      rw [here] at this
      omega
  rw [reused.layer]
  exact { b with
    count := count
    sockets := are
    all := all
    ports := fun p => (b.ports p).trans <| by
      constructor
      · rintro ⟨i, old, at_, rfl⟩
        obtain ⟨_, now⟩ := named at_.row at_.bound
        exact ⟨i, _, ⟨at_.lt.trans_le more, now, at_.bound⟩, rfl⟩
      · rintro ⟨i, next, at_, rfl⟩
        obtain ⟨old, _, read, rfl⟩ := bound at_.row at_.bound
        exact ⟨i, old, ⟨inside read, read, at_.bound⟩, rfl⟩
    apart := fun i j _ _ _ _ ri rj pi pj => by
      obtain ⟨one, _, wasI, rfl⟩ := bound ri pi
      obtain ⟨other, _, wasJ, rfl⟩ := bound rj pj
      exact b.apart i j one other (inside wasI) (inside wasJ) wasI wasJ pi pj
    report := by
      have was := b.report
      unfold PublicSourceReport at was ⊢
      split at was
      · exact was
      · obtain ⟨error, at_, none_, lt, there⟩ := was
        exact ⟨error, at_, none_, lt.trans_le more, live there⟩
    perm := by
      have none_ : (List.range (n'.val - n.val)).flatMap (fun k =>
          tagged.filterMap fun e => if e.1.val = n.val + k then some e.2.taken else none) = [] :=
        List.flatMap_eq_nil_iff.mpr fun k _ => List.filterMap_eq_nil_iff.mpr fun e mem =>
          ite_eq_right (by have := (b.tagPresent e mem).1; omega)
      rw [← Nat.add_sub_cancel' more, List.range_add, List.flatMap_append, List.flatMap_map, none_, List.append_nil]
      exact b.perm
    far := fun i past => b.far i (more.trans past)
    boot := {
      mode := b.boot.mode
      ports := fun p => (b.boot.ports p).trans <| by
        constructor
        · rintro ⟨i, old, at_, rfl⟩
          obtain ⟨_, now⟩ := named at_.row at_.bound
          exact ⟨i, _, { lt := at_.lt.trans_le more, row := now, bound := at_.bound, acquiring := at_.acquiring
                         boot := at_.boot }, rfl⟩
        · rintro ⟨i, next, at_, rfl⟩
          obtain ⟨old, _, read, rfl⟩ := bound at_.row at_.bound
          exact ⟨i, old, { lt := inside read, row := read, bound := at_.bound, acquiring := at_.acquiring
                           boot := at_.boot }, rfl⟩
      acquiring := fun i next _ read holds => by
        cases was read with
        | @kept old _ was is =>
          subst is; obtain ⟨port, any, remote⟩ := b.boot.acquiring i old (inside was) was holds; exact ⟨port, any, remote⟩
        | refit was _ refit =>
          rw [refit.is] at holds
          exact absurd refit.port (b.boot.acquiring i _ (inside was) was holds).1
        | new _ bare => rw [bare.choose_spec.2.off.2] at holds; cases holds }
    present := fun e mem => (b.present e mem).imp (·.trans_le more) live
    tagPresent := fun e mem => (b.tagPresent e mem).imp (·.trans_le more) live
    emptyRow := fun i lt none_ => by
      obtain ⟨_, there⟩ := are.there laws (all ▸ lt)
      cases Library.ok_inj (none_.symm.trans there)
    fifo := fun i next _ read => by
      cases was read with
      | kept was is =>
        subst is
        have old := b.fifo i _ (inside was) was
        exact ⟨old.handle, RxQueue.socket old.rx rfl rfl rfl rfl, old.tx⟩
      | refit was size refit =>
        have old := b.fifo i _ (inside was) was
        obtain ⟨none_, free⟩ := old.idle refit.idle
        rw [none_]
        exact .of_empty (refit.row size (old.handle.trans (ite_eq_left refit.port))) free
      | new past bare =>
        obtain ⟨_, size, unbound⟩ := bare
        obtain ⟨none_, free⟩ := quiet past
        rw [none_]
        exact .of_empty ((unbound.gotQueues size).row size (b.far i past)) free }

/-- The checks of a row say what they said, and those of a new row nothing. -/
private theorem checks_reused (laws : RowsLawful (udpRowsOf udp)) (reused : UdpLayerReused udp before after)
    (checks : UdpTableChecksTrue (udpMemOf udp) c before) : UdpTableChecksTrue (udpMemOf udp) c after := by
  intro i next read
  rcases reused.back laws read with ⟨old, was, one⟩ | ⟨_, _, _, bare⟩
  · have true_ := checks i old was
    cases one with
    | «same» | settled => exact true_
    | refit _ _ refit => rw [refit.is]; exact true_
  · rw [bare.unbound]
    exact ⟨nofun, .inl rfl, .inl rfl⟩

/-- **A UDP table whose free places were reused keeps its history**, and the run says which queues they have now. -/
theorem _root_.StackEffect.UdpLayerReused.source_state (laws : RowsLawful (udpRowsOf udp))
    (reused : UdpLayerReused udp before after) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n before l h q tagged entries refusal) :
    ∃ n' run items q', n'.val = n.val + rowsMade run ∧ UdpRefits (UdpRowRefitted udp before.rows after.rows) run items ∧
      PublicSourceState (udpMemOf udp) c₀ facts₀ n' after (l ++ run) (h ++ items.map PublicUdpHistoryItem.layerEvent)
        q' tagged entries refusal := by
  obtain ⟨n', sockets, count, more, are, all, each⟩ := reused.sockets laws st.body.sockets st.body.count st.body.all
  obtain ⟨run, items, made, refits, now⟩ := PublicSourceRunKept.reused ⟨st.run, st.kept⟩ each
  refine ⟨n', run, items, _, by omega,
    refits.imp fun _ _ => reused.refitted laws st.body.sockets are all, { now with
    body := ?_
    slotSound := by rw [reused.layer]; exact st.slotSound
    lookupSound := by rw [reused.layer]; exact st.lookupSound
    checks := checks_reused laws reused st.checks }⟩
  rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, refits.projects, List.append_nil,
    ← publicUdpPortHistory_eq]
  exact st.body.reused laws reused count more are all

end StackGlue.Poll
