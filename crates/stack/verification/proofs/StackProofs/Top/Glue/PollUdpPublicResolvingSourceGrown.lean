import StackProofs.Top.Glue.PollPublicUdpTableGrown
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRun
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry
import UdpLayer.Top.RowsGrownStands
import UdpLayer.Top.UnboundRowStands

/-! # The public source history over a table that grew

Nothing is queued on the new row, no port is bound to it, and `rfc/udp` has one more place for a socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the model's run gains when a table grew, or did not. -/
def udpGrowRun (more : Bool) : List RetainedUdpEvent := if more then [.configured .grow] else []

theorem PublicSourceRunKept.grown {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} (old : PublicSourceRunKept c₀ facts₀ l h q) (more : Bool) :
    ∃ live, PublicSourceRunKept c₀ facts₀ (l ++ udpGrowRun more) h { q with live := live } ∧
      cfgWithLive c₀ live =
        { cfgWithLive c₀ q.live with slotCount := (cfgWithLive c₀ q.live).slotCount + more.toNat } := by
  cases more with
  | false => exact ⟨q.live, by simpa [udpGrowRun] using old, rfl⟩
  | true =>
    have ran := Rfc.Runs.snoc old.run (show RetainedUdpEvent.step facts₀ c₀ q (.configured .grow) _ from rfl)
    refine ⟨_, ⟨ran, ?_⟩, by cases q.live <;> rfl⟩
    simpa only [udpGrowRun, ↓reduceIte, List.map_nil, List.append_nil] using
      publicUdpReading_append_layer (step := []) old.kept ⟨_, ran⟩ rfl rfl .nil .nil

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}

/-- A row for which the layer stands with no send is one on which nothing is queued. -/
private theorem PublicSourceRow.of_empty {c : Cfg} {q : Udp.Host.Run} {ups : List Up'}
    {entries : List PublicSourceEntry} {i : Usize} {sock : Socket U P}
    (row : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q ups i sock [])
    (free : ∀ e ∈ entries, e.slot ≠ i) : PublicSourceRow mem c q ups entries i sock [] := by
  obtain ⟨es, met, pay, tx⟩ := row.tx
  obtain rfl := List.forall₂_nil_right_iff.mp tx.sends
  exact ⟨row.handle, row.rx, [], met, pay, tx.view, tx.cap, fun e mem here => (free e mem here).elim, .nil, nofun, trivial⟩

theorem PublicSourceBody.rows_grown {c : Cfg} {s : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) {t : Rows} {added : List (Socket U P)}
    (grown : RowsGrown mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows t added)
    (off : ∀ row ∈ added, row.port = 0#u16 ∧ row.bootstrap = .Off)
    (stands : ∀ row ∈ added, ∀ i, handlePort ups i = nullPort → Row mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst { c with slotCount := c.slotCount + added.length } q.udp ups i row []) :
    ∃ n', PublicSourceBody mem { c with slotCount := c.slotCount + added.length } { s with rows := t } q ups n' tagged
      entries refusal := by
  have slots := udpSlotCount_grown b.count grown
  obtain ⟨n', count, more, reads⟩ := grown n b.count
  have bound := fun i row => grown.boundAt b.count count off (i := i) (row := row)
  have below : ∀ i : Usize, i.val < n.val → i.val < n'.val ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i :=
    fun i inside => ⟨by omega, by rw [reads, ite_eq_left inside]⟩
  have quiet : ∀ i : Usize, n.val ≤ i.val → pendingAtRow i tagged = [] := fun i past =>
    List.filterMap_eq_nil_iff.mpr fun e mem => ite_eq_right fun here => by
      have := (b.tagPresent e mem).1
      rw [here] at this
      omega
  exact ⟨n', { b with
    config := { b.config with cfg_ok := { b.config.cfg_ok with } }
    count := count
    slots := by rw [slots, b.slots]
    ports := fun p => by simpa only [bound] using b.ports p
    apart := fun i j si sj li lj ri rj bi bj =>
      let i' := (bound i si).mp ⟨li, ri, bi⟩
      let j' := (bound j sj).mp ⟨lj, rj, bj⟩
      b.apart i j si sj i'.lt j'.lt i'.row j'.row bi bj
    report := by
      have was := b.report
      unfold PublicSourceReport at was ⊢
      split at was
      · exact was
      · obtain ⟨error, at_, none_, inside, sock, read⟩ := was
        exact ⟨error, at_, none_, (below _ inside).1, sock, (below _ inside).2.trans read⟩
    perm := by
      have none_ : (List.range added.length).flatMap (fun k =>
          tagged.filterMap fun e => if e.1.val = n.val + k then some e.2.taken else none) = [] :=
        List.flatMap_eq_nil_iff.mpr fun k _ => List.filterMap_eq_nil_iff.mpr fun e mem =>
          ite_eq_right (by have := (b.tagPresent e mem).1; omega)
      rw [more, List.range_add, List.flatMap_append, List.flatMap_map, none_, List.append_nil]
      exact b.perm
    far := fun i past => b.far i (by omega)
    boot := b.boot.rows_grown grown b.count count off
    queuedPhase := fun e mem => by
      have old := b.queuedPhase e mem
      cases e <;> exact old
    present := fun e mem => (b.present e mem).elim fun inside read =>
      ⟨(below _ inside).1, read.imp fun _ => (below _ inside).2.trans⟩
    tagPresent := fun e mem => (b.tagPresent e mem).elim fun inside read =>
      ⟨(below _ inside).1, read.imp fun _ => (below _ inside).2.trans⟩
    emptyRow := fun i _ none_ => by
      rw [reads] at none_
      split at none_
      · exact b.emptyRow i ‹_› none_
      · have := List.getElem?_eq_none_iff.mp (Library.ok_inj none_)
        omega
    fifo := fun i sock _ read => by
      rcases grown.which b.count read with ⟨inside, was⟩ | ⟨past, new⟩
      · obtain ⟨handle, ⟨_, _, _, rx⟩, _, _, _, tx⟩ := b.fifo i sock inside was
        exact ⟨handle, ⟨_, _, _, { rx with }⟩, _, _, _,
          { tx with ordinary := tx.ordinary.imp fun _ _ sent => sent.with_sizes }⟩
      · rw [quiet i past]
        exact .of_empty (stands sock new i (b.far i past)) fun e mem here => by
            have := (b.present e mem).1
            rw [here] at this
            omega }⟩

/-- The checks of an unbound row say nothing. -/
private theorem unbound_checks {refM : core.convert.AsRef U (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {config : memory.Config} {sock : Socket U P} (fresh : UnboundRow refM refP config sock) (c : Cfg) :
    UdpRowChecksTrue c sock := by
  rw [fresh.unbound]
  exact ⟨nofun, .inl rfl, .inl rfl⟩

/-- **A UDP table that grew keeps its history.** Its rows may be more, and the run then says so. -/
theorem UdpTableGrown.source_state {UE : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {more : Bool}
    (grown : UdpTableGrown udp before after more) (places : before.queue_entries.val ≠ 0)
    (cap : c₀.cap ≤ before.queue_bytes.val) {l : List RetainedUdpEvent} {items : List PublicUdpHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n before.udp l items q tagged entries refusal) :
    ∃ n' q', PublicSourceState (udpMemOf udp) c₀ facts₀ n' after.udp (l ++ udpGrowRun more) items q' tagged entries
      refusal := by
  obtain ⟨added, length, rows, fresh⟩ := grown.storage.rows
  obtain ⟨live, kept, is⟩ := PublicSourceRunKept.grown ⟨st.run, st.kept⟩ more
  have host : after.udp = { before.udp with rows := after.udp.rows } := congrArg sockets.udp.UdpSockets.udp grown.fields
  have alike : (cfgWithLive c₀ q.live).cap = c₀.cap := by cases q.live <;> rfl
  have fits : ∀ {row}, row ∈ added → _ := fun new => grown.fits <| by
    cases more with
    | true => rfl
    | false => cases List.eq_nil_of_length_eq_zero length; cases new
  obtain ⟨n', body⟩ := st.body.rows_grown rows (fun row new => (fresh row new).off) fun row new i far =>
    (fresh row new).row places (alike ▸ cap) (fits new).1 (fits new).2 far
  rw [length, ← is, ← host] at body
  refine ⟨n', _, { run := kept.run, kept := kept.kept, body, slotSound := ?_, lookupSound := ?_, checks := ?_ }⟩
  · rw [host]; exact st.slotSound
  · rw [host]; exact st.lookupSound
  · intro i sock read
    rw [is]
    rcases rows.which st.body.count read with ⟨_, was⟩ | ⟨_, new⟩
    · exact st.checks i sock was
    · exact unbound_checks (fresh sock new) _

#print axioms UdpTableGrown.source_state

end StackGlue.Poll
