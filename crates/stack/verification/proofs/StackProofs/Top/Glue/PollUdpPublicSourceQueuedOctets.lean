import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollNetTraceUdpLedger

/-! # What a UDP socket's send queue holds

The entries of the queue are the accepted datagrams of its row that are still queued. So they are as many, and hold
as many octets: a sum over the lengths of the entries is the sum over those of the datagrams. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
  {ports boots : List Udp.Host.ReceivePort} {entries : List PublicSourceEntry} {i : Usize} {q : Queue U P}
  {pending : List Udp.Host.PendingSend} {es : List Meta} {met : Slice Meta} {pay : Slice U8}

/-- The places of the tracked entries of a row are those the ordinary run leaves out. -/
private theorem source_places (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos)
    (tracked : ∀ e ∈ entries, e.slot = i → e.pos < es.length) :
    ((es.zipIdx.filter fun x => publicSourceAt entries i x.2).map Prod.snd).Perm
      ((entries.filter fun e => e.slot = i).map (·.pos)) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun k => ?_
  · exact (List.filter_sublist.map _).nodup (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
  · exact List.pairwise_map.mpr (List.pairwise_filter.mpr (ordered.imp fun lt a b =>
      Nat.ne_of_lt (lt ((of_decide_eq_true a).trans (of_decide_eq_true b).symm))))
  · simp only [List.mem_map, List.mem_filter, publicSourceAt_iff, decide_eq_true_eq, and_assoc]
    constructor
    · rintro ⟨x, -, ⟨e, here, row, place⟩, rfl⟩
      exact ⟨e, here, row, place⟩
    · rintro ⟨e, here, row, rfl⟩
      exact ⟨(es[e.pos]'(tracked e here row), e.pos),
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _), ⟨e, here, row, rfl⟩, rfl⟩

/-- How many octets of the queue an ordinary packet takes: its IP options and its data. -/
def packetOctets (packet : Udp.Host.PendingSend) : Nat :=
  (Udp.Host.optionOctets packet.request ++ packet.request.data).length

/-- The entries of a row's queue have the lengths of its tracked entries and of its ordinary packets. -/
theorem PublicSourceTxQueue.sum (f : Nat → Nat)
    (tx : PublicSourceTxQueue mem c ports boots entries i q pending es met pay)
    (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos)
    (phase : ∀ e ∈ entries, e.QueuedPhase c) :
    (es.map (f ·.len.val)).sum = ((entries.filter fun e => e.slot = i).map (f ·.occ.payload.length)).sum +
      (pending.map (f <| packetOctets ·)).sum := by
  have inside : ∀ m ∈ es, m.offset.val + m.len.val ≤ pay.val.length := fun m here =>
    UdpRing.layout_bounds tx.view.layout (run m) (List.mem_map_of_mem here)
  -- The entry at a place of the queue.
  let long (k : Nat) : Nat := es[k]?.elim 0 (f ·.len.val)
  have sources : ((es.zipIdx.filter fun x => publicSourceAt entries i x.2).map
      ((fun m : Meta => f m.len.val) ∘ Prod.fst)).sum =
      ((entries.filter fun e => e.slot = i).map (f ·.occ.payload.length)).sum := by
    have places := ((source_places (es := es) ordered fun e here row => by
      obtain ⟨_, read, _⟩ := tx.tracked e here row
      exact (List.getElem?_eq_some_iff.mp read).1).map long).sum_nat
    rw [List.map_map, List.map_map] at places
    refine (congrArg List.sum (List.map_congr_left fun x here => ?_)).trans
      (places.trans (congrArg List.sum (List.map_congr_left fun e here => ?_)))
    · simp [long, List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp here).1]
    · obtain ⟨here, row⟩ := List.mem_filter.mp here
      obtain ⟨m, read, match_⟩ := tx.tracked e here (of_decide_eq_true row)
      obtain ⟨_, wire⟩ := match_.wire (phase e here) (inside m (List.mem_of_getElem? read))
      simpa [long, read, PublicSourceEntry.payload] using congrArg f wire.lenEq
  have ordinary : ((publicOrdinaryFrom entries i 0 es).map (f ·.len.val)).sum =
      (pending.map (f <| packetOctets ·)).sum := by
    have sent := tx.ordinary
    have here : ∀ m ∈ publicOrdinaryFrom entries i 0 es, m ∈ es := fun _ => mem_of_publicOrdinaryFrom
    generalize publicOrdinaryFrom entries i 0 es = ms at sent here ⊢
    clear tx
    induction sent with
    | nil => rfl
    | cons one _ ih =>
      obtain ⟨first, others⟩ := List.forall_mem_cons.mp here
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih others, packetOctets, ← one.data, octs_length,
        octetsOf_length (inside _ first)]
  rw [← sources, ← ordinary, publicOrdinaryFrom, List.map_map, ← List.sum_append, ← List.map_append]
  conv_lhs => rw [← List.zipIdx_map_fst 0 es, List.map_map]
  exact ((List.filter_append_perm _ es.zipIdx).map _).sum_nat.symm

/-- The tracked entries and the ordinary packets of a row are its accepted datagrams that are still queued. -/
theorem UdpLedgerHolds.sum (f : Nat → Nat) {accepted : List PublicUdpOrdinalEntry} (holds : UdpLedgerHolds accepted)
    (i : Usize) :
    (((accepted.filterMap (·.sourceEntry)).filter fun e => e.slot = i).map (f ·.occ.payload.length)).sum +
      ((pendingAtRow i (accepted.filterMap (·.ordinaryEntry))).map (f <| packetOctets ·)).sum =
    ((accepted.filter fun e => e.accepted.slot = i ∧ e.queued.isSome).map (f ·.accepted.payload.length)).sum := by
  induction accepted with
  | nil => rfl
  | cons entry rest ih =>
    specialize ih fun e here => holds e (List.mem_cons_of_mem _ here)
    obtain ⟨sent, _, queued, _⟩ := entry
    cases queued with
    | none => simpa [PublicUdpOrdinalEntry.sourceEntry, PublicUdpOrdinalEntry.ordinaryEntry] using ih
    | some place =>
      have held : place.Holds sent := holds _ List.mem_cons_self place rfl
      cases place with
      | source e =>
        have row : e.slot = sent.slot := PublicSourceOccurrence.Sends.slot held
        have data : e.occ.payload = sent.payload := (PublicSourceOccurrence.Sends.datagram held).2.2.1
        by_cases here : sent.slot = i <;>
          simp_all [List.filterMap_cons, PublicUdpOrdinalEntry.sourceEntry, PublicUdpOrdinalEntry.ordinaryEntry,
            PublicUdpOrdinalPosition.sourceEntry, PublicUdpOrdinalPosition.ordinaryEntry, Nat.add_assoc]
      | ordinary slot _ packet =>
        obtain ⟨rfl, asked, _⟩ := held
        have data : packetOctets packet = sent.payload.length := by
          rw [packetOctets, asked, sent.octets]; exact octs_length _
        by_cases here : sent.slot = i <;>
          simp_all [List.filterMap_cons, PublicUdpOrdinalEntry.sourceEntry, PublicUdpOrdinalEntry.ordinaryEntry,
            PublicUdpOrdinalPosition.sourceEntry, PublicUdpOrdinalPosition.ordinaryEntry, pendingAtRow,
            Nat.add_left_comm]

#print axioms PublicSourceTxQueue.sum
#print axioms UdpLedgerHolds.sum

end StackGlue.Poll
