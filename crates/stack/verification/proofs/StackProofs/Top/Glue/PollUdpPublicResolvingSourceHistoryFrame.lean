import UdpLayer.Top.NextLeft
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import UdpLayer.Top.SocketsKept

/-! # Frame for a native step that writes one UDP row

`PublicSourceBody.write_row` is the frame for every step that writes one row and
changes only what is queued on it: an accepted send of any kind, a source check of
one row, a head that leaves. The step states its own row's queue, head and tail.
All else comes from the state before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Frame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- From `before` to `after` row `slot` went from `row` to `row'`, the same receive
port holding the same datagrams. Every other row and UDP field is the same. -/
structure UdpSendRowWritten (mem : memory.Memory UM U P Rows Addr) (before after : UdpState) (slot : Usize)
    (row row' : Socket U P) : Prop extends OneRow mem before after slot row row' where
  port : row'.port = row.port
  address : row'.address = row.address
  remote : row'.remote = row.remote
  bootstrap : row'.bootstrap = row.bootstrap
  rx : row'.rx = row.rx
  size : SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx row'.tx

/-- Only the send queue changed, and how many of its datagrams wait for the layer below. -/
theorem UdpSendRowWritten.of_tx {mem : memory.Memory UM U P Rows Addr} {before after : UdpState} {slot : Usize}
    {row : Socket U P} {tx : Queue U P} {waiting : Usize}
    (one : OneRow mem before after slot row { row with tx, waiting })
    (size : SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx tx) :
    UdpSendRowWritten mem before after slot row { row with tx, waiting } := ⟨one, rfl, rfl, rfl, rfl, rfl, size⟩

/-- What is queued on row `slot` after the step, and nothing else. -/
structure PublicSourceRowStep (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (s : UdpState)
    (q : Udp.Host.Run) (slot : Usize) (row' : Socket U P) (entries entries' : List PublicSourceEntry) (pending : List Udp.Host.PendingSend) : Prop where
  others : ∀ e : PublicSourceEntry, e.slot ≠ slot → (e ∈ entries' ↔ e ∈ entries)
  ordered : entries'.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos
  queuedPhase : ∀ e ∈ entries', e.slot = slot → e.QueuedPhase c
  queue : ∃ es met pay, PublicSourceTxQueue mem c q.host.ports q.host.bootstrap entries' slot row'.tx pending
    es met pay
  /-- Only a datagram to an IPv6 remote waits for a lookup. -/
  waits : ∀ e ∈ entries', e.slot = slot → e.wait ≠ .none → e.occ.isV6

/-- The ordinary packets after the step: only row `slot` has others, and the
model's host, owed errors and port counter are the same. -/
structure PublicSourceRunStep (q q' : Udp.Host.RunWithResolution) (slot : Usize)
    (tagged tagged' : List (Usize × Udp.Host.PendingSend)) : Prop where
  host : q'.udp.host = q.udp.host
  errors : q'.udp.errors = q.udp.errors
  binds : q'.udp.ephemeralBinds = q.udp.ephemeralBinds
  sockets : q'.udp.sockets = q.udp.sockets
  agrees : q'.agrees
  queueMap : tagged'.map Prod.snd = q'.pending
  other : ∀ i, i ≠ slot → pendingAtRow i tagged' = pendingAtRow i tagged
  tags : ∀ e ∈ tagged', e ∈ tagged ∨ e.1 = slot

theorem PublicSourceRunStep.refl {q : Udp.Host.RunWithResolution} {tagged : List (Usize × Udp.Host.PendingSend)}
    (agrees : q.agrees) (queueMap : tagged.map Prod.snd = q.pending) (slot : Usize) :
    PublicSourceRunStep q q slot tagged tagged :=
  ⟨rfl, rfl, rfl, rfl, agrees, queueMap, fun _ _ => rfl, fun _ h => .inl h⟩

theorem PublicSourceBody.write_row {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {q q' : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {entries entries' : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {slot : Usize} {row row' : Socket U P}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (slotLt : slot.val < n.val)
    (w : UdpSendRowWritten mem s s' slot row row') (runs : PublicSourceRunStep q q' slot tagged tagged')
    (step : PublicSourceRowStep mem c s q.udp slot row' entries entries' (pendingAtRow slot tagged')) :
    PublicSourceBody mem c s' q' ups n tagged' entries' refusal := by
  have hCases : ∀ {i sock}, (uRowsPf mem).row s'.rows i = ok (some sock) →
      (i = slot ∧ sock = row') ∨ (i ≠ slot ∧ (uRowsPf mem).row s.rows i = ok (some sock)) := by
    intro i sock hR
    by_cases h : i = slot
    · subst h; exact .inl ⟨rfl, (Option.some.inj (Library.ok_inj (w.written.symm.trans hR))).symm⟩
    · exact .inr ⟨h, (w.other i h).symm.trans hR⟩
  have hLive : ∀ {i}, (∃ sock, (uRowsPf mem).row s.rows i = ok (some sock)) →
      ∃ sock, (uRowsPf mem).row s'.rows i = ok (some sock) := by
    intro i old
    by_cases h : i = slot
    · subst h; exact ⟨_, w.written⟩
    · rw [w.other i h]; exact old
  have sameAt : ∀ {i}, i ≠ slot → ∀ k, publicSourceAt entries' i k = publicSourceAt entries i k :=
    fun hi => publicSourceAt_congr fun e he => step.others e (he ▸ hi)
  have hCount' : (uRowsPf mem).count s'.rows = ok n := w.count.trans b.count
  have portEq : portOfSock row' = portOfSock row := by simp [portOfSock, w.port, w.address, w.remote]
  have hTags : ∀ e ∈ tagged', e.1.val < n.val ∧ ∃ sock, (uRowsPf mem).row s'.rows e.1 = ok (some sock) := by
    intro e he
    rcases runs.tags e he with old | here
    · exact ⟨(b.tagPresent e old).1, hLive (b.tagPresent e old).2⟩
    · rw [here]; exact ⟨slotLt, _, w.written⟩
  have hRows : ∀ i, (uRowsPf mem).row s'.rows i = if i = slot then ok (some row') else (uRowsPf mem).row s.rows i :=
    fun i => by
      by_cases h : i = slot
      · subst h; simpa using w.written
      · simpa [h] using w.other i h
  have report : PublicSourceReport mem s' q'.udp.errors n refusal := by
    rw [runs.errors]
    have old := b.report
    cases refusal with
    | none => rw [w.fields]; exact old
    | some r =>
      obtain ⟨err, errAt, errors, lt, live⟩ := old
      exact ⟨by rw [w.fields]; exact err, by rw [w.fields]; exact errAt, errors, lt, hLive live⟩
  have perm := flatMap_filterMap_perm_map (n := n) fun e he => (hTags e he).1
  rw [runs.queueMap, show q'.pending.map _ = _ from runs.agrees] at perm
  refine
    { b with
      config := by rw [w.fields]; exact b.config
      bootstrapMode := by rw [w.fields]; exact b.bootstrapMode
      ephemeral := by rw [w.fields, runs.binds]; exact b.ephemeral
      count := hCount'
      sockets := by
        rw [runs.sockets]
        exact b.sockets.written w.read hRows { rx := w.rx ▸ .refl _, tx := w.size } w.port w.address w.remote
      all := by rw [runs.sockets]; exact b.all
      ports := fun p => ?_
      nodup := by rw [runs.host]; exact b.nodup
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      heldPorts := by rw [runs.host]; exact b.heldPorts
      report := report
      sentBound := by rw [runs.errors, runs.host]; exact b.sentBound
      perm := perm
      boot := boot_replace b.boot (by rw [runs.host]) slot row row' w.read hRows w.port w.bootstrap w.address w.remote
      agrees := runs.agrees
      queueMap := runs.queueMap
      ordered := step.ordered
      queuedPhase := fun e he => ?_
      present := fun e he => ?_
      emptyRow := fun i hi hR => ?_
      fifo := fun i sock hi hR => ?_
      tagPresent := hTags
      waits := fun e he => ?_ }
  · rw [runs.host, b.ports p]
    constructor
    · rintro ⟨i, si, hb, rfl⟩
      by_cases h : i = slot
      · subst h
        obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans w.read))
        exact ⟨i, row', ⟨hb.lt, w.written, by rw [w.port]; exact hb.bound⟩, portEq.symm⟩
      · exact ⟨i, si, { hb with row := (w.other i h).trans hb.row }, rfl⟩
    · rintro ⟨i, si, hb, rfl⟩
      rcases hCases hb.row with ⟨rfl, rfl⟩ | ⟨_, old⟩
      · exact ⟨i, row, ⟨hb.lt, w.read, by rw [← w.port]; exact hb.bound⟩, portEq⟩
      · exact ⟨i, si, { hb with row := old }, rfl⟩
  · rcases hCases hRi with ⟨rfl, rfl⟩ | ⟨_, oldI⟩ <;> rcases hCases hRj with ⟨hJ, rfl⟩ | ⟨_, oldJ⟩
    · exact (hNe hJ.symm).elim
    · rw [portEq]; exact b.apart i j row sj hi hj w.read oldJ (by rwa [← w.port]) hPj hNe
    · subst hJ; rw [portEq]; exact b.apart i j si row hi hj oldI w.read hPi (by rwa [← w.port]) hNe
    · exact b.apart i j si sj hi hj oldI oldJ hPi hPj hNe
  · by_cases h : e.slot = slot
    · exact step.queuedPhase e he h
    · exact b.queuedPhase e ((step.others e h).mp he)
  · by_cases h : e.slot = slot
    · rw [h]; exact ⟨slotLt, _, w.written⟩
    · obtain ⟨lt, live⟩ := b.present e ((step.others e h).mp he)
      exact ⟨lt, hLive live⟩
  · rw [hRows] at hR
    by_cases h : i = slot
    · rw [ite_eq_left h] at hR; cases Library.ok_inj hR
    · rw [ite_eq_right h] at hR; rw [runs.other i h]; exact b.emptyRow i hi hR
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
    · have prior := b.fifo i row hi w.read
      exact ⟨by rw [w.port, portEq]; exact prior.handle,
        by rw [runs.host]; exact RxQueue.socket prior.rx w.rx w.port w.address w.remote,
        by rw [runs.host]; exact step.queue⟩
    · obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i sock hi old
      refine ⟨handle, by rw [runs.host]; exact rx, es, met, pay, tx.view, fun e he hSlot => ?_, ?_,
        by rw [publicOrdinaryFrom_congr fun j _ _ => sameAt h j]; exact tx.plain, tx.packed⟩
      · exact tx.tracked e ((step.others e (hSlot ▸ h)).mp he) hSlot
      · rw [publicOrdinaryFrom_congr fun j _ _ => sameAt h j, runs.host, runs.other i h]; exact tx.ordinary
  · by_cases h : e.slot = slot
    · exact step.waits e he h
    · exact b.waits e ((step.others e h).mp he)

/-- The body reads the history only through the port of each handle. -/
theorem PublicSourceBody.with_ups {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups ups' : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal)
    (same_ : ∀ i : Usize, handlePort ups' i = handlePort ups i) :
    PublicSourceBody mem c s q ups' n tagged entries refusal :=
  { b with
    far := fun i past => (same_ i).trans (b.far i past)
    emptyRow := fun i inside read => ⟨(b.emptyRow i inside read).1, (same_ i).trans (b.emptyRow i inside read).2⟩
    fifo := fun i sock inside read =>
      { b.fifo i sock inside read with handle := (same_ i).trans (b.fifo i sock inside read).handle } }

end Frame

#print axioms PublicSourceBody.write_row
end StackGlue.Poll
