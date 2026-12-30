import TcpLayer.Lemmas.ReceiveGives.Answer
import TcpLayer.Top.Calls.DialledRow
import TcpLayer.Top.Calls.HeardInCall
import TcpLayer.Top.Calls.LeftAlone
import TcpLayer.Top.Calls.NotRebuilt
import TcpLayer.Top.Calls.SegmentBrought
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
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h more : List LayerEvSettle} {nm : TcpName}
  {row : conn.Conn Bf Rn} {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16}
  {remote : Lookup.Socket Address} {c : Bool} {route : Option (List Nat)}

/-- No record has a bare segment. -/
theorem record_shape (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {n : Nat} :
    ShapeOk (entries ((subLog n (toHostLog (project l))).map Tagged.ev)) := fun e inside => by
  obtain ⟨v, there, of_⟩ := TcpLayerReceiveGives.mem_entries.mp inside
  obtain ⟨x, logged, rfl⟩ := List.mem_map.mp there
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, reads, -, -⟩ := base.witness
  have record := reads.1 _ (mem_names_of_conn_mem (mem_of_mem_subLog logged))
  rw [record.ownEvents, List.mem_flatten] at there
  obtain ⟨_, own, there⟩ := there
  obtain ⟨d, member, rfl⟩ := List.mem_map.mp own
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 d member
  exact trace.1 e (TcpLayerReceiveGives.mem_entries.mpr ⟨_, List.mem_append_right _ there, of_⟩)

/-- The record of an active OPEN has no rebuilt SYN and no bare segment. -/
theorem dial_shaped (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) c route))⟩ ∈ toHostLog (project l)) :
    ∀ x ∈ subLog (tcpNameId nm) (toHostLog (project l)),
      (∀ e, x.ev ≠ .rebuilt e) ∧ ∀ r, x.ev ≠ .entry (.wire (.received r)) := fun _ inside =>
  ⟨not_rebuilt rel opened (mem_of_mem_subLog inside), fun _ is =>
    record_shape rel _ (mem_entries (.inl is) (List.mem_map_of_mem inside))⟩

/-- The record of a dial ran no more segments in a call than it heard there. -/
theorem dial_ran_heard (rel : TcpRel mem laws config key cookieKey deviceMtu s (l ++ es) h)
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) c route))⟩ ∈ toHostLog (project (l ++ es))) :
    (rxs (ranIn (toHostLog (project es)) (tcpNameId nm))).length ≤
      (subLog (tcpNameId nm) (toHostLog (project es))).countP (Heard ·.ev) :=
  heard_ran fun x inside => dial_shaped rel opened x (by
    rw [project_append, toHostLog_append, TcpLayerTopRecoverable.subLog_append]
    exact List.mem_append_right _ inside)

/-- The segments that a dial ran in a call are no more than TCP took from IP. -/
theorem dial_ran_le (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more))
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) c route))⟩ ∈ toHostLog (project (l ++ es))) :
    (rxs (ranIn (toHostLog (project es)) (tcpNameId nm))).length ≤
      (belows more).countP isUp :=
  (dial_ran_heard rel' opened).trans (heard_in_call rel.1.below rel'.1 _)

/-- **A segment for a dial whose row stays open.** -/
theorem dial_took (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) c route))⟩ ∈ toHostLog (project l))
    {x : SegmentIn} (brought : Brought mem deviceMtu s s' ⟨⟨here, port⟩, remote⟩ x)
    (slot : SlotSome mem s' nm.row row) (same : row.generation = nm.generation)
    (open_ : row.incarnation.state ≠ .Closed) :
    ∃ es more ran, TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ more) ∧
      (∀ e, .above e ∉ more) ∧
      ranIn (toHostLog (project (l ++ es))) (tcpNameId nm) = ranIn (toHostLog (project l)) (tcpNameId nm) ++ ran ∧
      (rxs ran = [] ∨ ∃ r m before later, ran = before ++ .received r :: later ∧ rxs before = [] ∧ rxs later = [] ∧
        x = Rx.input r m ∧ r.seg.header = parseHeader x.bytes) ∧
      ∃ cs c net, DialledRow laws config key cookieKey deviceMtu s' (l ++ es) nm row cs c net ∧
        c.pair = ⟨⟨here, port⟩, remote⟩ := by
  obtain ⟨⟨now, b, a, src, dst, _, _, evidence, run, reads, pairIs, over, accept, enters⟩, plain⟩ := brought
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  have early := (List.getElem?_eq_some_iff.mp at_).1
  have joined (es) : toHostLog (project (l ++ es)) = toHostLog (project l) ++ toHostLog (project es) := by
    rw [project_append, toHostLog_append]
  obtain ⟨_, es, _, ran, rel', -, -, rfl | ⟨rfl, -⟩⟩ := taken_or_left_alone now b rel evidence <;>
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
    have openFirst := let ⟨_, _, base, _⟩ := rel'; base.opened.first (tcpNameId nm)
    have going : ended z.proto = false := by
      obtain ⟨d, active, -⟩ := TcpLayerTopInv.active_of_open rows slot open_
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
    exact ⟨es, _, _, rel', by simp, split_, .inr ⟨r, m, _, _, adds, quiet.1, quiet.2, octets, header⟩,
      dialledRow_of_open rel' opened' slot same open_⟩
  · have none_ : rxs (ranIn (toHostLog (project es)) (tcpNameId nm)) = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp count)
    exact ⟨es, _, _, rel', by simp, split_, .inl none_, dialledRow_of_open rel' opened' slot same open_⟩

end TcpTop
