import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollUdpRetainedBundleDrain
import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressSocket

/-! # The error native code keeps in a UDP socket's entry

`note_error` is the only write to an entry while a frame is received, a lookup failure is reported or
UDP's reports are pulled. It writes for an ICMP error UDP hands up, and for each refusal of a socket's
datagram UDP hands up. It keeps the last error, and only for a named socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The entry after native `note_error`. Only a named socket keeps the error. -/
def udpEntryNoted (error : sockets.udp.UdpError) (entry : sockets.UdpEntry) :
    sockets.UdpEntry :=
  match entry.state with
  | .Named => { entry with error := some error }
  | .Free | .Leaving => entry

/-- The entries after `notes`, in order. -/
def udpEntriesAfter (notes : List UdpNote) (entries : List sockets.UdpEntry) : List sockets.UdpEntry :=
  notes.foldl (fun left note => left.modify note.1.val (udpEntryNoted note.2)) entries

/-- The note the socket layer takes from what UDP hands up for an arrival. -/
def udpArrivalNotes : UdpEffect.TakeArrival → List UdpNote
  | .Up (.Icmp slot _ error) => [(slot, .Icmp error.message)]
  | _ => []

/-- The notes of the arrivals in a UDP history, in order. -/
def udpHistoryNotes (history : List UdpPullHistoryItem) : List UdpNote :=
  history.flatMap fun
    | .up (.record report) => udpArrivalNotes (.Up report)
    | _ => []

theorem udpHistoryNotes_append (first second : List UdpPullHistoryItem) :
    udpHistoryNotes (first ++ second) = udpHistoryNotes first ++ udpHistoryNotes second := List.flatMap_append

theorem udpHistoryNotes_arrival (record : Bl) (result : UdpEffect.TakeArrival) :
    udpHistoryNotes (.below record :: answer result) = udpArrivalNotes result := by
  cases result <;> simp [udpHistoryNotes, answer, udpArrivalNotes]

section UdpEntriesNoted

variable {UM UE U P Rows Addr : Type}
local notation "UdpSet" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- From `before` to `after` the socket layer changed the UDP state and wrote
`notes` to the entries. Nothing else in its UDP part changed. -/
structure UdpEntriesNoted (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSet)
    (notes : List UdpNote) : Prop where
  fields : after = { before with udp := after.udp, entries := after.entries }
  entries : ∃ old new : Slice sockets.UdpEntry,
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old ∧
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new ∧
    new.val = udpEntriesAfter notes old.val

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpEntriesNoted.trans {first second third : UdpSet} {notes more : List UdpNote}
    (left : UdpEntriesNoted udp first second notes) (right : UdpEntriesNoted udp second third more) :
    UdpEntriesNoted udp first third (notes ++ more) := by
  obtain ⟨old, mid, readOld, readMid, eq⟩ := left.entries
  obtain ⟨mid', new, readMid', readNew, eq'⟩ := right.entries
  obtain rfl := Library.ok_inj (readMid.symm.trans readMid')
  refine ⟨?_, old, new, readOld, readNew, by rw [eq', eq, udpEntriesAfter, udpEntriesAfter, udpEntriesAfter,
    List.foldl_append]⟩
  rw [right.fields, left.fields]

/-- Only the UDP state changed. -/
theorem UdpEntriesNoted.of_udp
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSet} (same_ : after = { before with udp := after.udp }) :
    UdpEntriesNoted udp before after [] := by
  obtain ⟨old, _, read, _, _⟩ := entries before.entries
  have kept : after.entries = before.entries := by rw [same_]
  exact ⟨by rw [kept]; exact same_, old, old, read, by rw [kept]; exact read, rfl⟩

private theorem set_opt_map {α : Type} (l : List α) (i : Nat) (f : α → α) :
    l.set_opt i (l[i]?.map f) = l.modify i f := by
  induction l generalizing i with
  | nil => simp
  | cons x rest ih => cases i <;> simp [ih]

theorem udp_note_error_noted
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (before : UdpSet) (slot : Usize) (error : sockets.udp.UdpError) :
    ∃ after, sockets.udp.UdpSockets.note_error udp before slot error = ok after ∧ after.udp = before.udp ∧
      UdpEntriesNoted udp before after [(slot, error)] := by
  obtain ⟨old, back, read, run, view⟩ := socket_note_error_eq udp entries before slot error
  refine ⟨_, run, rfl, rfl, old, _, read, view, ?_⟩
  simp only [udpEntriesAfter, List.foldl_cons, List.foldl_nil, Slice.set_opt_val_eq]
  exact set_opt_map old.val slot.val (udpEntryNoted error)

/-- The set after `notes`, as the list of its entries. -/
theorem udpNoted_noted
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (notes : List UdpNote) :
    ∀ {before after : UdpSet}, udpNoted udp before notes = ok after → UdpEntriesNoted udp before after notes := by
  induction notes with
  | nil =>
    intro before after run
    cases Library.ok_inj run
    exact .of_udp entries rfl
  | cons note rest ih =>
    intro before after run
    obtain ⟨mid, one, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, one', _, noted⟩ := udp_note_error_noted entries before note.1 note.2
    obtain rfl := Library.ok_inj (one'.symm.trans one)
    exact noted.trans (ih run)

/-- What the socket layer noted of UDP's reports, as the list of its entries. -/
theorem _root_.StackGlue.UdpSetAfter.noted
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSet} {out : Udp UM U P Rows Addr} {reports : List Ab}
    (run : UdpSetAfter udp before after out reports) :
    UdpEntriesNoted udp before after (udpReportNotes (udpSizes out) reports) := by
  have noted := udpNoted_noted entries (udpReportNotes (udpSizes out) reports) run.run
  exact ⟨by rw [run.fields], noted.entries⟩

end UdpEntriesNoted

section SocketCallbacks

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- One native socket arrival. A UDP record goes to UDP, and an ICMP error UDP
hands up is noted. Any other record leaves the whole UDP part as it was. -/
theorem socket_arrive_udp_entries
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {now : U64} {record : Bl} {refusal}
    (run : (socketUpper tcp udp).arrive before now record = ok (refusal, after)) :
    (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok fictionet_layer_udp.PROTOCOL ∧
      ∃ result, (UdpTakes udp.fictionet_layer_udpmemoryMemoryInst).arrive before.udp.udp now record =
        ok (result, after.udp.udp) ∧ UdpEntriesNoted udp before.udp after.udp (udpArrivalNotes result)) ∨
    (∃ number, fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok number ∧ number ≠ fictionet_layer_udp.PROTOCOL ∧ after.udp = before.udp) := by
  obtain ⟨number, routed⟩ := upward_protocol_total record
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before now record = ok (refusal, after) at run
  by_cases isUdp : number = fictionet_layer_udp.PROTOCOL
  · subst isUdp
    refine .inl ⟨routed, ?_⟩
    rcases socket_arrive_udp_run tcp udp entries run with ⟨_, result, native⟩ | ⟨_, routed', other, _⟩
    · refine ⟨result, native, ?_⟩
      rw [socket_arrive_udp_eq tcp udp before now record result after.udp.udp routed native] at run
      unfold finishUdpArrival at run
      cases result with
      | Done | Held | Refused _ =>
        exact .of_udp entries (congrArg (·.udp) (Library.ok_pair_inj run).2).symm
      | Up report =>
        cases report with
        | Icmp slot _ error =>
          obtain ⟨noted, note, sameUdp, entriesNoted⟩ := udp_note_error_noted entries
            { before.udp with udp := after.udp.udp } slot (.Icmp error.message)
          obtain ⟨_, note', run⟩ := Library.bind_ok_inv run
          obtain rfl := Library.ok_inj (note.symm.trans note')
          have eq : after.udp = noted := (congrArg (·.udp) (Library.ok_pair_inj run).2).symm
          rw [eq]
          have first : UdpEntriesNoted udp before.udp { before.udp with udp := after.udp.udp } [] :=
            .of_udp entries rfl
          exact first.trans entriesNoted
        | _ => exact .of_udp entries (congrArg (·.udp) (Library.ok_pair_inj run).2).symm
    · exact (other (Library.ok_inj (routed'.symm.trans routed))).elim
  · refine .inr ⟨number, routed, isUdp, ?_⟩
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
    simp only [routed, isUdp, ↓reduceIte, Std.bind_ok] at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases answer <;> rw [← (Library.ok_pair_inj run).2]
    · rw [← (Library.ok_pair_inj run).2]

/-- The native path lesson writes no entry. -/
theorem socket_learn_entries
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {lesson : Option fictionet_interface_datagrams.TooBig}
    (run : (socketUpper tcp udp).too_big_taken before = ok (lesson, after)) :
    UdpEntriesNoted udp before.udp after.udp [] := by
  refine .of_udp entries ?_
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp before = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
  obtain ⟨⟨tcpLesson, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases tcpLesson with
  | some report => rw [← (Library.ok_pair_inj run).2]
  | none =>
    unfold Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
    simp only [Std.bind_ok, uncurry_apply_pair] at run
    rw [← (Library.ok_pair_inj run).2]

/-- The native `unblocked` writes no entry. -/
theorem socket_unblocked_entries
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} (run : (socketUpper tcp udp).unblocked before = ok after) :
    UdpEntriesNoted udp before.udp after.udp [] := by
  refine .of_udp entries ?_
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp before = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, udpRun, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  unfold sockets.udp.UdpSockets.unblock at udpRun
  split at udpRun
  · obtain ⟨_, _, udpRun⟩ := Library.bind_ok_inv udpRun
    cases Library.ok_inj udpRun; rfl
  · cases Library.ok_inj udpRun; rfl

/-- The note for a refusal IP gave does not read the sizes. -/
theorem UdpSendErrorDrainReports.notes {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {u out : Udp UM U P Rows Addr} {reports : List Ab} (recorded : UdpSendErrorDrainReports mem now u out reports)
    (sizes other : Usize × Usize) : udpReportNotes sizes reports = udpReportNotes other reports := by
  induction recorded with
  | done _ => rfl
  | ipRefusal _ _ _ ih => simp only [udpReportNotes, List.flatMap_cons] at ih ⊢; rw [ih]

/-- The native `failed_v6` of the socket layer: TCP's, UDP's, then the pulls. The entries take one note
for each refusal of a socket's datagram those pulls hand up. `arrived_changed` is set when UDP owed a
refusal. -/
theorem socket_failed_v6_entries
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {now : U64} {token : U128}
    (run : (socketUpper tcp udp).failed_v6 before now token = ok after) :
    ∃ marked, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp now token = ok marked ∧
      UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now marked after.udp.udp ∧
      after.arrived_changed = (before.arrived_changed || marked.send_error.isSome) ∧
      ∀ reports, UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst now marked
          after.udp.udp reports →
        ∀ sizes, UdpEntriesNoted udp before.udp after.udp (udpReportNotes sizes reports) := by
  obtain ⟨_, marked, pulled, _, step, pulls, noted, eq⟩ := socket_failed_v6_eq run
  refine ⟨marked, step, pulls.toDrain, by rw [eq], fun reports recorded sizes => ?_⟩
  rw [recorded.notes sizes]
  obtain ⟨rfl, _⟩ := recorded.toPulls.unique pulls
  exact noted.noted entries

end SocketCallbacks

#print axioms socket_arrive_udp_entries
#print axioms socket_failed_v6_entries

end StackGlue.Poll
