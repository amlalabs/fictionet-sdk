import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollNetTraceUdpLedger

/-! # The octets of a UDP socket's send queue

The entries of the queue are the accepted datagrams of its row that are still queued. So they hold as many
octets as those datagrams. -/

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

/-- The entries of a row's queue hold the octets of its tracked entries and of its ordinary packets. -/
theorem PublicSourceTxQueue.octets (tx : PublicSourceTxQueue mem c ports boots entries i q pending es met pay)
    (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) {chosen : Usize}
    {err : Option fictionet_interface_datagrams.SendRefusal} (phase : ∀ e ∈ entries, e.QueuedPhase c chosen err) :
    (es.map (·.len.val)).sum = ((entries.filter fun e => e.slot = i).map (·.occ.payload.length)).sum +
      (pending.map (·.request.data.length)).sum := by
  have inside : ∀ m ∈ es, m.offset.val + m.len.val ≤ pay.val.length := fun m here =>
    UdpRing.layout_bounds tx.view.layout (run m) (List.mem_map_of_mem here)
  -- The length of the entry at a place of the queue.
  let long (k : Nat) : Nat := es[k]?.elim 0 (·.len.val)
  have sources : ((es.zipIdx.filter fun x => publicSourceAt entries i x.2).map
      ((fun m : Meta => m.len.val) ∘ Prod.fst)).sum =
      ((entries.filter fun e => e.slot = i).map (·.occ.payload.length)).sum := by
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
      simpa [long, read, PublicSourceEntry.payload] using wire.lenEq
  have ordinary : ((publicOrdinaryFrom entries i 0 es).map (·.len.val)).sum =
      (pending.map (·.request.data.length)).sum := by
    have sent := tx.ordinary
    have here : ∀ m ∈ publicOrdinaryFrom entries i 0 es, m ∈ es := fun _ => mem_of_publicOrdinaryFrom
    generalize publicOrdinaryFrom entries i 0 es = ms at sent here ⊢
    clear tx
    induction sent with
    | nil => rfl
    | cons one _ ih =>
      obtain ⟨first, others⟩ := List.forall_mem_cons.mp here
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih others, ← one.data, octs_length,
        octetsOf_length (inside _ first)]
  rw [← sources, ← ordinary, publicOrdinaryFrom, List.map_map, ← List.sum_append, ← List.map_append]
  conv_lhs => rw [← List.zipIdx_map_fst 0 es, List.map_map]
  exact ((List.filter_append_perm _ es.zipIdx).map _).sum_nat.symm

/-- The tracked entries and the ordinary packets of a row are its accepted datagrams that are still queued. -/
theorem UdpLedgerHolds.octets {accepted : List PublicUdpOrdinalEntry} (holds : UdpLedgerHolds accepted) (i : Usize) :
    (((accepted.filterMap (·.sourceEntry)).filter fun e => e.slot = i).map (·.occ.payload.length)).sum +
      ((pendingAtRow i (accepted.filterMap (·.ordinaryEntry))).map (·.request.data.length)).sum =
    ((accepted.filter fun e => e.accepted.slot = i ∧ e.queued.isSome).map (·.accepted.data.length)).sum := by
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
        have data : e.occ.payload = sent.data := (PublicSourceOccurrence.Sends.datagram held).2.2
        by_cases here : sent.slot = i <;>
          simp_all [List.filterMap_cons, PublicUdpOrdinalEntry.sourceEntry, PublicUdpOrdinalEntry.ordinaryEntry,
            PublicUdpOrdinalPosition.sourceEntry, PublicUdpOrdinalPosition.ordinaryEntry, Nat.add_assoc]
      | ordinary slot _ packet =>
        obtain ⟨rfl, asked, _⟩ := held
        have data : packet.request.data.length = sent.data.length := by rw [asked]; exact octs_length _
        by_cases here : sent.slot = i <;>
          simp_all [List.filterMap_cons, PublicUdpOrdinalEntry.sourceEntry, PublicUdpOrdinalEntry.ordinaryEntry,
            PublicUdpOrdinalPosition.sourceEntry, PublicUdpOrdinalPosition.ordinaryEntry, pendingAtRow,
            Nat.add_left_comm]

#print axioms PublicSourceTxQueue.octets
#print axioms UdpLedgerHolds.octets

end StackGlue.Poll
