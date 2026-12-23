import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistorySendStep

/-! # One more entry at the end of a row

`PublicSourceBody.append_entry` queues one outside the ordinary run and
`PublicSourceBody.append_ready` an ordinary packet. The row may be empty, hold any
entries, and have a lookup of its own. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Append

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPp (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `m` was pushed behind `es` on `tx`, which is now `tx'`. Every older entry kept
its octets. -/
structure UdpSendPushed (mem : memory.Memory UM U P Rows Addr) (tx tx' : Queue U P) (es : List Meta)
    (met met' : Slice Meta) (pay pay' : Slice U8) (m : Meta) : Prop where
  before : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    tx es met pay
  after : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    tx' (es ++ [m]) met' pay'
  length : pay'.length = pay.length
  keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e

theorem UdpSendPushed.nonempty {mem : memory.Memory UM U P Rows Addr} {tx tx' : Queue U P} {es : List Meta}
    {met met' : Slice Meta} {pay pay' : Slice U8} {m : Meta} (p : UdpSendPushed mem tx tx' es met met' pay pay' m) :
    tx'.len ≠ 0#usize := by
  intro empty
  have := p.after.len
  rw [empty] at this
  simp at this

/-- A queue that took a datagram is not the queue it was. -/
theorem UdpSendPushed.moved {mem : memory.Memory UM U P Rows Addr} {tx tx' : Queue U P} {es : List Meta}
    {met met' : Slice Meta} {pay pay' : Slice U8} {m : Meta} (p : UdpSendPushed mem tx tx' es met met' pay pay' m) :
    tx' ≠ tx := by
  rintro rfl
  have := p.before.len.symm.trans p.after.len
  simp at this

theorem PublicSourceTxQueue.tracked_lt {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {entries : List PublicSourceEntry} {i : Usize} {q : Queue U P}
    {pending : List Udp.Host.PendingSend} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (queue : PublicSourceTxQueue mem c ports boots entries i q pending es met pay) :
    ∀ e ∈ entries, e.slot = i → e.pos < es.length := fun e he at_ =>
  let ⟨_, get, _⟩ := queue.tracked e he at_
  (List.getElem?_eq_some_iff.mp get).1

/-- The older entries of the row, over the new octets. -/
private theorem older_tracked {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {entries : List PublicSourceEntry} {i : Usize} {tx tx' : Queue U P}
    {pending : List Udp.Host.PendingSend} {es : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {m : Meta}
    (queue : PublicSourceTxQueue mem c ports boots entries i tx pending es met pay)
    (p : UdpSendPushed mem tx tx' es met met' pay pay' m) :
    ∀ e ∈ entries, e.slot = i → ∃ x, (es ++ [m])[e.pos]? = some x ∧ e.Match pay'.val x := by
  intro e he at_
  obtain ⟨x, get, entry⟩ := queue.tracked e he at_
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp get
  exact ⟨x, by rw [List.getElem?_append_left lt]; exact get, entry.octets (p.keeps x (eq ▸ List.getElem_mem lt))⟩

private theorem older_ordinary {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {entries : List PublicSourceEntry} {i : Usize} {tx tx' : Queue U P}
    {pending : List Udp.Host.PendingSend} {es : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {m : Meta}
    (queue : PublicSourceTxQueue mem c ports boots entries i tx pending es met pay)
    (p : UdpSendPushed mem tx tx' es met met' pay pay' m) :
    List.Forall₂ (RetainedSendOf c ports boots pay'.val) (publicOrdinaryFrom entries i 0 es) pending := by
  obtain ⟨length, get⟩ := List.forall₂_iff_get.mp queue.ordinary
  refine List.forall₂_iff_get.mpr ⟨length, fun k h₁ h₂ => ?_⟩
  have sent := get k h₁ h₂
  have octets := p.keeps _ (mem_of_publicOrdinaryFrom (List.get_mem _ ⟨k, h₁⟩))
  exact { sent with data := by rw [octets]; exact sent.data }

/-- A row with nothing queued waits for nothing and names no entry. -/
private theorem empty_row {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {slot : Usize} {row : Socket U P} {met : Slice Meta} {pay : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (slotLt : slot.val < n.val)
    (read : (uRowsPp mem).row s.rows slot = ok (some row))
    (queue : PublicSourceTxQueue mem c q.udp.host.ports q.udp.host.bootstrap entries slot row.tx
      (pendingAtRow slot tagged) [] met pay) :
    row.wait_v6 = .None ∧ pendingAtRow slot tagged = [] ∧ lookups slot = .none := by
  refine ⟨b.emptyReady _ row slotLt read (UScalar.eq_of_val_eq queue.view.len),
    List.forall₂_nil_left_iff.mp queue.ordinary, ?_⟩
  by_contra some_
  obtain ⟨e, he, at_, _⟩ := b.lookupHead slot some_
  exact absurd (queue.tracked_lt e he at_) (Nat.not_lt_zero _)

theorem PublicSourceBody.append_entry {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {row : Socket U P} {tx' : Queue U P} {es : List Meta} {m : Meta}
    {met met' : Slice Meta} {pay pay' : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (slotLt : e.slot.val < n.val)
    (w : UdpSendRowWritten mem s s' e.slot row { row with tx := tx' })
    (p : UdpSendPushed mem row.tx tx' es met met' pay pay' m)
    (last : e.pos = es.length) (phase : e.QueuedPhase c s.chosen s.send_error) (entry : e.Match pay'.val m) :
    PublicSourceBody mem c s' q ups n tagged (entries ++ [e]) lookups refusal := by
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (b.fifo _ row slotLt w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det p.before queue.view
  have earlier := queue.tracked_lt
  have top : publicSourceAt (entries ++ [e]) e.slot 0 =
      (publicSourceAt entries e.slot 0 || decide (es.length = 0)) := by
    simp [publicSourceAt, last]
  have newest : ∀ j, j < es.length → publicSourceAt (entries ++ [e]) e.slot j = publicSourceAt entries e.slot j := by
    intro j lt
    have : es.length ≠ j := by omega
    simp [publicSourceAt, last, this]
  refine b.write_row slotLt w (.refl b.agrees b.queueMap _)
    { others := fun o ho => ?_
      ordered := ?_
      queuedPhase := fun o ho _ => ?_
      lookupsOther := fun _ _ => rfl
      lookupHead := fun some_ => ?_
      queue := ⟨es ++ [m], met', pay', p.after, p.length ▸ queue.cap, fun o ho at_ => ?_, ?_, ?_⟩
      head := fun _ => ?_
      emptyReady := fun empty => (p.nonempty empty).elim
      tails := fun packet hp => ?_ }
  · simp only [List.mem_append, List.mem_singleton, or_iff_left_iff_imp]
    rintro rfl; exact (ho rfl).elim
  · refine List.pairwise_append.mpr ⟨b.ordered, List.pairwise_singleton _ _, fun o ho o' ho' at_ => ?_⟩
    obtain rfl := List.mem_singleton.mp ho'
    rw [last]; exact earlier o ho at_
  · rcases List.mem_append.mp ho with old | new
    · exact b.queuedPhase o old
    · obtain rfl := List.mem_singleton.mp new; exact phase
  · obtain ⟨o, ho, rest⟩ := b.lookupHead _ some_
    exact ⟨o, List.mem_append_left _ ho, rest⟩
  · rcases List.mem_append.mp ho with old | new
    · exact older_tracked queue p o old at_
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨m, by rw [last]; simp, entry⟩
  · rw [publicOrdinaryFrom_append, publicOrdinaryFrom_one, ite_eq_left (by simp [publicSourceAt, last]),
      List.append_nil, publicOrdinaryFrom_congr fun j _ hi => newest j (by omega)]
    exact older_ordinary queue p
  · rw [publicOrdinaryFrom_append, publicOrdinaryFrom_one, ite_eq_left (by simp [publicSourceAt, last]),
      List.append_nil, publicOrdinaryFrom_congr fun j _ hi => newest j (by omega)]
    exact queue.plain
  · rw [top]
    by_cases h0 : es.length = 0
    · obtain rfl := List.eq_nil_of_length_eq_zero h0
      obtain ⟨wait, _, none_⟩ := empty_row b slotLt w.read queue
      simpa [none_, ColdWildcardLookup.native] using wait
    · have old := b.heads _ row slotLt w.read fun hz => h0 (by
        have := queue.view.len; rw [hz] at this; exact this.symm)
      simpa [h0] using old
  · rw [top] at hp
    by_cases h0 : es.length = 0
    · obtain rfl := List.eq_nil_of_length_eq_zero h0
      rw [(empty_row b slotLt w.read queue).2.1] at hp; simp at hp
    · exact b.tailsReady _ packet (by simpa [h0] using hp)

/-- The model run with one more taken SEND. -/
def udpRunTaken (q : Udp.Host.RunWithResolution) (packet : Udp.Host.PendingSend) : Udp.Host.RunWithResolution :=
  { q with udp := { q.udp with sending := q.udp.sending ++ [packet.taken] }, pending := q.pending ++ [packet] }

theorem PublicSourceBody.append_ready {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n slot : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row : Socket U P} {tx' : Queue U P} {es : List Meta} {m : Meta} {packet : Udp.Host.PendingSend}
    {met met' : Slice Meta} {pay pay' : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (slotLt : slot.val < n.val)
    (w : UdpSendRowWritten mem s s' slot row { row with tx := tx' })
    (p : UdpSendPushed mem row.tx tx' es met met' pay pay' m)
    (sent : RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay'.val m packet)
    (ready : packet.resolution = .ready) (other : ¬ IsBootstrapMeta m) :
    PublicSourceBody mem c s' (udpRunTaken q packet) ups n (tagged ++ [(slot, packet)]) entries lookups
      refusal := by
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (b.fifo _ row slotLt w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det p.before queue.view
  have pend : pendingAtRow slot (tagged ++ [(slot, packet)]) = pendingAtRow slot tagged ++ [packet] := by
    rw [pendingAtRow_append_one, ite_eq_left rfl]
  have runs : PublicSourceRunStep q (udpRunTaken q packet) slot tagged (tagged ++ [(slot, packet)]) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, fun i other => ?_, fun e he => ?_⟩
    · change (q.pending ++ [packet]).map Udp.Host.PendingSend.taken = q.udp.sending ++ [packet.taken]
      rw [List.map_append, show q.pending.map _ = _ from b.agrees]; rfl
    · rw [List.map_append, b.queueMap]; rfl
    · rw [pendingAtRow_append_one, ite_eq_right other]
    · rcases List.mem_append.mp he with old | new
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp new; exact .inr rfl
  refine b.write_row slotLt w runs
    { others := fun _ _ => Iff.rfl
      ordered := b.ordered
      queuedPhase := fun o ho _ => b.queuedPhase o ho
      lookupsOther := fun _ _ => rfl
      lookupHead := b.lookupHead slot
      queue := ⟨es ++ [m], met', pay', p.after, p.length ▸ queue.cap, older_tracked queue p, ?_, ?_⟩
      head := fun _ => ?_
      emptyReady := fun empty => (p.nonempty empty).elim
      tails := fun x hx => ?_ }
  · have fresh : publicSourceAt entries slot (0 + es.length) = false := by
      rw [Bool.eq_false_iff, Ne, publicSourceAt_iff]
      rintro ⟨e, he, at_, pos⟩
      have := queue.tracked_lt e he at_
      omega
    rw [pend, publicOrdinaryFrom_append, publicOrdinaryFrom_one, fresh]
    exact UdpLayerTop.forall₂_append (older_ordinary queue p) (.cons sent .nil)
  · intro x hx
    rw [publicOrdinaryFrom_append] at hx
    rcases List.mem_append.mp hx with old | new
    · exact queue.plain x old
    · obtain rfl := List.mem_singleton.mp (mem_of_publicOrdinaryFrom new); exact other
  · rw [pend]
    by_cases h0 : es.length = 0
    · obtain rfl := List.eq_nil_of_length_eq_zero h0
      obtain ⟨wait, noPackets, none_⟩ := empty_row b slotLt w.read queue
      split
      · simpa [none_, ColdWildcardLookup.native] using wait
      · exact ⟨packet, by rw [noPackets]; rfl, by change HeadResolution row.wait_v6 _; rw [wait, ready]; exact .ready⟩
    · have old := b.heads _ row slotLt w.read fun hz => h0 (by
        have := queue.view.len; rw [hz] at this; exact this.symm)
      split at old
      · rename_i here; rw [ite_eq_left here]; exact old
      · rename_i here
        rw [ite_eq_right here]
        obtain ⟨x, first, status⟩ := old
        exact ⟨x, by rw [List.head?_append, first]; rfl, status⟩
  · rw [pend, List.drop_append] at hx
    rcases List.mem_append.mp hx with old | new
    · exact b.tailsReady _ x old
    · obtain rfl := List.mem_singleton.mp (List.mem_of_mem_drop new); exact ready

/-- Every entry queued before the push. -/
theorem PublicSourceBody.kept_ahead {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n slot : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row : Socket U P} {tx' : Queue U P} {es : List Meta} {m : Meta}
    {met met' : Slice Meta} {pay pay' : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal)
    (w : UdpSendRowWritten mem s s' slot row { row with tx := tx' })
    (p : UdpSendPushed mem row.tx tx' es met met' pay pay' m) :
    (∀ e ∈ entries, e.KeptAhead mem s.rows s'.rows) ∧ ∀ e ∈ entries, e.slot = slot → e.pos < es.length := by
  constructor
  · intro e he
    obtain ⟨inside, old, read⟩ := b.present e he
    obtain ⟨es₀, met₀, pay₀, tx⟩ := (b.fifo _ old inside read).tx
    obtain ⟨x, get, entry⟩ := tx.tracked e he rfl
    by_cases here : e.slot = slot
    · obtain rfl := Option.some.inj (Library.ok_inj (w.read.symm.trans (here ▸ read)))
      obtain ⟨rfl, rfl, rfl⟩ := view_det p.before tx.view
      obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp get
      exact ⟨row, { row with tx := tx' }, es, [m], met, met', x, pay, pay', read,
        by rw [here]; exact w.written, rfl, p.before, p.after, get, entry,
        entry.octets (p.keeps x (eq ▸ List.getElem_mem lt))⟩
    · exact ⟨old, old, es₀, [], met₀, met₀, x, pay₀, pay₀, read, (w.other _ here).trans read, rfl, tx.view,
        by rw [List.append_nil]; exact tx.view, get, entry, entry⟩
  · intro e he at_
    have inside : slot.val < n.val := at_ ▸ (b.present e he).1
    obtain ⟨es₀, met₀, pay₀, tx⟩ := (b.fifo _ row inside w.read).tx
    obtain ⟨rfl, rfl, rfl⟩ := view_det p.before tx.view
    exact tx.tracked_lt e he at_

end Append

#print axioms PublicSourceBody.append_entry
#print axioms PublicSourceBody.append_ready
#print axioms PublicSourceBody.kept_ahead

end StackGlue.Poll
