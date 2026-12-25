import TcpLayer.Top.Calls.DialledRow
import TcpLayer.Top.Calls.HeardOnRecord
import TcpLayer.Top.Calls.LeftAlone
import TcpLayer.Top.Calls.NotRebuilt
import TcpLayer.Top.Join.ProjectCrossed
import TcpLayer.Top.Join.SegmentCrossed

/-! # What a segment that arrives adds to the record of an active OPEN

`heard_ran`: a record ran no more segments than it heard. `dial_took`: TCP is given a segment with an ACK for the two
sockets of an active OPEN whose row is open after the call. The record of the OPEN ran this segment and no other in the
call, or TCP left it alone and the record ran none; and the row matches the connection log that holds what the
record ran. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.Lookup TcpLayerTopInv TcpLayerTopJoin
open TcpProtoSpec.SendStream (proj_append)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

theorem ranIn_append {Message : Type} (log more : List (HostEv Message)) (nm : Nat) :
    ranIn (log ++ more) nm = ranIn log nm ++ ranIn more nm := by
  simp only [ranIn, TcpLayerTopRecoverable.subLog_append, List.map_append, TcpLayerTopJoin.entries_append, proj_append]

theorem rxs_received (p q : List Event) (r : Rx) : rxs (p ++ .received r :: q) = rxs p ++ r :: rxs q := by
  simp [rxs, Event.rx?]

/-- One segment with an ACK behind one other. -/
private theorem Acked.of_two {p q : List Event} {r : Rx} (one : (rxs p).length ≤ 1) (adds : rxs q = [r])
    (ack : r.seg.header.flags.ack = true) : Acked (p ++ q) := fun before x later is some_ => by
  have all := congrArg rxs is
  rw [rxs, List.filterMap_append, ← rxs, ← rxs, adds, rxs_received] at all
  have := congrArg List.length all
  have := List.length_pos_of_ne_nil some_
  simp only [List.length_append, List.length_cons, List.length_nil] at *
  obtain none_ : rxs later = [] := List.length_eq_zero_iff.mp (by omega)
  rw [none_] at all
  cases (List.append_inj' all rfl).2
  exact ack

/-- An event of a record that is neither a rebuilt SYN nor a bare segment runs a segment only when it heard one. -/
theorem heard_ran {Message : Type} {log : List (HostEv Message)} {nm : Nat}
    (shaped : ∀ x ∈ subLog nm log, (∀ e, x.ev ≠ .rebuilt e) ∧ ∀ r, x.ev ≠ .entry (.wire (.received r))) :
    (rxs (ranIn log nm)).length ≤ (subLog nm log).countP (Heard ·.ev) := by
  unfold ranIn
  generalize subLog nm log = record at shaped ⊢
  induction record with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    have later := ih fun y inside => shaped y (List.mem_cons_of_mem _ inside)
    obtain ⟨notRebuilt, notWire⟩ := shaped x List.mem_cons_self
    rw [← List.singleton_append, List.map_append, TcpLayerTopJoin.entries_append, proj_append, rxs,
      List.filterMap_append, List.length_append, List.countP_append]
    refine Nat.add_le_add ?_ later
    obtain ⟨pair, opens, ev⟩ := x
    cases ev with
    | rebuilt e => exact (notRebuilt e rfl).elim
    | entry e =>
      cases e with
      | wire w => cases w <;> first | exact (notWire _ rfl).elim | exact Nat.zero_le _
      | user _ call => cases call <;> exact Nat.zero_le _
      | received => exact Nat.le_refl _
      | _ => exact Nat.zero_le _
    | _ => exact Nat.zero_le _

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h more : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn} {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16}
  {remote : Lookup.Socket Address} {c : Bool} {route : Option (List Nat)}

/-- The record of an active OPEN has no rebuilt SYN and no bare segment. -/
theorem dial_shaped (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) c route))⟩ ∈ toHostLog (project l)) :
    ∀ x ∈ subLog (tcpNameId nm) (toHostLog (project l)),
      (∀ e, x.ev ≠ .rebuilt e) ∧ ∀ r, x.ev ≠ .entry (.wire (.received r)) := fun x inside => by
  refine ⟨not_rebuilt rel opened (mem_of_mem_subLog inside), fun r is => ?_⟩
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, reads, -, -⟩ := base.witness
  have record := reads.1 _ (mem_names_of_conn_mem opened)
  have logged := List.mem_map_of_mem (f := Tagged.ev) inside
  rw [record.ownEvents, List.mem_flatten] at logged
  obtain ⟨_, own, logged⟩ := logged
  obtain ⟨d, member, rfl⟩ := List.mem_map.mp own
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 d member
  exact trace.1 (.wire (.received r)) (mem_entries (.inl is) (List.mem_append_right _ logged))

/-- The record of a dial ran no more segments in a call than it heard there. -/
theorem dial_ran_heard (rel : TcpRel mem laws config key cookieKey deviceMtu s (l ++ es) h)
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) c route))⟩ ∈ toHostLog (project (l ++ es))) :
    (rxs (ranIn (toHostLog (project es)) (tcpNameId nm))).length ≤
      (subLog (tcpNameId nm) (toHostLog (project es))).countP (Heard ·.ev) :=
  heard_ran fun x inside => dial_shaped rel opened x (by
    rw [project_append, toHostLog_append, TcpLayerTopRecoverable.subLog_append]
    exact List.mem_append_right _ inside)

/-- The segments that a dial heard in a call are no more than TCP took. -/
theorem dial_ran_le (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more))
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) c route))⟩ ∈ toHostLog (project (l ++ es))) :
    (rxs (ranIn (toHostLog (project es)) (tcpNameId nm))).length ≤
      (tookBelow tcpReadingWithSettle h more).countP (FromPeer ·) := by
  have ran := dial_ran_heard rel' opened
  have took := rel'.1.below
  rw [List.flatMap_append, rel.1.below, tookBelow_append] at took
  have took := List.append_cancel_left took
  rw [List.nil_append, base_below] at took
  rw [← took]
  obtain ⟨-, _, base, -⟩ := rel'
  obtain ⟨_, reads, -, -⟩ := base.witness
  rw [project_append, toHostLog_append] at reads
  exact ran.trans (heard_le_took fun x inside =>
    named_of_heard reads (List.mem_append_right _ (mem_of_mem_subLog inside)))

/-- **A segment for a dial whose row stays open.** -/
theorem dial_took (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {b a}
    (evidence : tcpArrivalEvidence deviceMtu b) (run : (tcpTakes mem).arrive s now b = ok (a, s'))
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) c route))⟩ ∈ toHostLog (project l))
    (one : (rxs (ranIn (toHostLog (project l)) (tcpNameId nm))).length ≤ 1)
    {src dst : Address} {x : SegmentIn}
    (reads : ∀ done, tcpReadingWithSettle.below done (.record b) = .host (.segment src dst x))
    (pairIs : arrivedFor src dst x.bytes = ⟨⟨here, port⟩, remote⟩)
    {net : Network} (over : network (arrivedFor src dst x.bytes) = some net) {seg : Segment}
    (accept : Received net x.bytes (.accept seg)) (plain : optionArea x.bytes = [])
    (enters : ∀ a : Arrival, a.segment.header = parseHeader x.bytes →
      a.broadcastDestination = x.facts.broadcastDestination → a.sourceValid = x.facts.sourceValid →
      discardsIngress a = false) (ack : (parseHeader x.bytes).flags.ack = true)
    (slot : SlotSome mem s' nm.row row) (same : row.generation = nm.generation)
    (open_ : row.incarnation.state ≠ .Closed) :
    ∃ es more ran, TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more) ∧
      (∀ e, .above e ∉ more) ∧
      ranIn (toHostLog (project (l ++ es))) (tcpNameId nm) = ranIn (toHostLog (project l)) (tcpNameId nm) ++ ran ∧
      (rxs ran = [] ∨ ∃ r m before later, ran = before ++ .received r :: later ∧ rxs before = [] ∧ rxs later = [] ∧
        x = Rx.input r m ∧ r.seg.header = parseHeader x.bytes) ∧
      ∃ cs c net, DialledRow laws config key cookieKey deviceMtu s' (l ++ es) nm row cs c net ∧
        c.pair = ⟨⟨here, port⟩, remote⟩ := by
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  have early := (List.getElem?_eq_some_iff.mp at_).1
  have joined (es) : toHostLog (project (l ++ es)) = toHostLog (project l) ++ toHostLog (project es) := by
    rw [project_append, toHostLog_append]
  obtain ⟨_, ran, ⟨es, rel', -⟩ | ⟨-, -, -, es, rel', -⟩⟩ := taken_or_left_alone now b rel evidence <;>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run) <;>
    have opened' := joined es ▸ List.mem_append_left (toHostLog (project es)) opened <;>
    have count := dial_ran_le rel rel' opened' <;>
    have split_ := (congrArg (ranIn · (tcpNameId nm)) (joined es)).trans (ranIn_append ..)
  · have at' := (show (toHostLog (project (l ++ es)))[i]? = _ by
      rw [joined, List.getElem?_append_left early]).trans at_
    have took := rel'.1.below
    rw [List.flatMap_append, rel.1.below, tookBelow_append] at took
    have took : (project es).flatMap CallsEv.below = [.host (.segment src dst x)] := by
      rw [← base_below (config := config) (deviceMtu := deviceMtu) (key := key) (cookieKey := cookieKey),
        List.append_cancel_left took]
      simp [tookBelow, reads]
    obtain ⟨k, e, place, inside, -⟩ := first_segment took
    have member := List.mem_of_getElem? place
    have place : (toHostLog (project (l ++ es)))[(toHostLog (project l)).length + k]? = some e := by
      rw [joined, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, place]
    obtain ⟨cs, z, own, rows, last, now_⟩ := dial_last rel' opened'
    have named := mem_names_of_conn_mem opened'
    have openFirst := let ⟨_, _, base, _⟩ := rel'; base.open_first (tcpNameId nm)
    have going : ended z.proto = false := by
      obtain ⟨d, active, -⟩ := TcpLayerAcceptance.active_of_open rows slot open_
      have is : slotRecordId nm.row row = tcpNameId nm := by unfold slotRecordId; rw [same]
      obtain rfl : d = z := Option.some.inj ((is ▸ active.2.2.1).symm.trans last)
      exact active.2.2.2.not_ended
    obtain ⟨given_, holds⟩ := held_since_open own openFirst (rows.listen_start_clean _ named) at' last going
      (fun quiet => quiet_log quiet.1 quiet.2 (now_.resolve_left (Bool.eq_false_iff.mp going)))
      (Nat.lt_add_right k early)
    obtain ⟨y, r, m, rfl, -, ev, octets, header⟩ := segment_on_record own place inside given_
      (by rw [pairIs, holds]; exact List.mem_singleton_self _) over accept plain enters
    obtain ⟨first, rest, record⟩ := List.append_of_mem (mem_subLog_of_entry member)
    have adds : ranIn (toHostLog (project es)) (tcpNameId nm) =
        proj (entries (first.map Tagged.ev)) ++ .received r :: proj (entries (rest.map Tagged.ev)) := by
      rw [ranIn, record, List.map_append, TcpLayerTopJoin.entries_append, proj_append, List.map_cons, ev]; rfl
    have single : (rxs (ranIn (toHostLog (project es)) (tcpNameId nm))).length ≤ 1 := count.trans List.countP_le_length
    rw [adds, rxs_received] at single
    have quiet : rxs (proj (entries (first.map Tagged.ev))) = [] ∧ rxs (proj (entries (rest.map Tagged.ev))) = [] := by
      simp only [List.length_append, List.length_cons, ← List.length_eq_zero_iff] at single ⊢; omega
    refine ⟨es, _, _, rel', by simp, split_, .inr ⟨r, m, _, _, adds, quiet.1, quiet.2, octets, header⟩,
      dialledRow_of_open rel' opened' (split_ ▸ .of_two one ?_ (header ▸ ack)) slot same open_⟩
    rw [adds, rxs_received, quiet.1, quiet.2]; rfl
  · have none_ : rxs (ranIn (toHostLog (project es)) (tcpNameId nm)) = [] := by simpa [tookBelow] using count
    exact ⟨es, _, _, rel', by simp, split_, .inl none_, dialledRow_of_open rel' opened'
      (.of_one (by rw [split_, rxs, List.filterMap_append, ← rxs, ← rxs, none_, List.append_nil]; exact one))
      slot same open_⟩

end TcpTop
