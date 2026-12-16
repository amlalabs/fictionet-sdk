import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollUdpRetainedBundleDrain
import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressSocket

/-! # The ICMP message native code keeps in a UDP socket's entry

`note_icmp` is the only write to an entry while a frame is received or a lookup
failure is reported. It writes for an ICMP error UDP hands up, and for each
`AddressUnreachable6` refusal pulled after a failed lookup. It keeps the last
message, and only for a named socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The entry after native `note_icmp`. Only a named socket keeps the message. -/
def udpEntryNoted (message : fictionet_interface_datagrams.IcmpMessage) (entry : sockets.UdpEntry) :
    sockets.UdpEntry :=
  match entry.state with
  | .Named => { entry with icmp := some message }
  | .Free | .Leaving => entry

/-- A row and the ICMP message noted for it. -/
abbrev UdpNote := Usize × fictionet_interface_datagrams.IcmpMessage

/-- The entries after `notes`, in order. -/
def udpEntriesAfter (notes : List UdpNote) (entries : List sockets.UdpEntry) : List sockets.UdpEntry :=
  notes.foldl (fun left note => left.modify note.1.val (udpEntryNoted note.2)) entries

/-- The note the socket layer takes from what UDP hands up for an arrival. -/
def udpArrivalNotes : UdpEffect.TakeArrival → List UdpNote
  | .Up (.Icmp slot _ error) => [(slot, error.message)]
  | _ => []

/-- The notes of the arrivals in a UDP history, in order. -/
def udpHistoryNotes (history : List UdpPullHistoryItem) : List UdpNote :=
  history.flatMap fun
    | .up (.record report) => udpArrivalNotes (.Up report)
    | _ => []

/-- The notes the socket layer takes from the reports it pulls after a failed
lookup. A refusal for another reason leaves no note. -/
def udpFailureNotes (reports : List Ab) : List UdpNote :=
  reports.flatMap fun
    | .IpResult (some slot) (.Refused .AddressUnreachable6) =>
      [(slot, fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6)]
    | _ => []

theorem udpHistoryNotes_append (first second : List UdpPullHistoryItem) :
    udpHistoryNotes (first ++ second) = udpHistoryNotes first ++ udpHistoryNotes second := List.flatMap_append

theorem udpFailureNotes_append (first second : List Ab) :
    udpFailureNotes (first ++ second) = udpFailureNotes first ++ udpFailureNotes second := List.flatMap_append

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

theorem udp_note_icmp_noted
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (before : UdpSet) (slot : Usize) (message : fictionet_interface_datagrams.IcmpMessage) :
    ∃ after, sockets.udp.UdpSockets.note_icmp udp before slot message = ok after ∧ after.udp = before.udp ∧
      UdpEntriesNoted udp before after [(slot, message)] := by
  obtain ⟨old, back, read, run, view⟩ := socket_note_icmp_eq udp entries before slot message
  refine ⟨_, run, rfl, rfl, old, _, read, view, ?_⟩
  simp only [udpEntriesAfter, List.foldl_cons, List.foldl_nil, Slice.set_opt_val_eq]
  exact set_opt_map old.val slot.val (udpEntryNoted message)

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
          obtain ⟨noted, note, sameUdp, entriesNoted⟩ := udp_note_icmp_noted entries
            { before.udp with udp := after.udp.udp } slot error.message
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

/-- The socket part the native pull loop returns, and its `arrived_changed`. -/
private def drainedSockets (out : U32 × Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
    Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize ×
    U64 × U64 × BootstrapMode UM × Option fictionet_interface_datagrams.TooBig ×
    UE × Usize × Usize × Usize × Usize × Usize × Bool) : sockets.udp.UdpSockets UM UE U P Rows Addr × Bool :=
  let (set, rows, turn, chosen, src4, src6, addrs, max4, max6, err, slot, key, binds, stamp,
    mode, tooBig, entries, count, queueEntries, queueBytes, maxPayload4, maxPayload6, arrived) := out
  (⟨set, ⟨rows, turn, chosen, src4, src6, addrs, max4, max6, err, slot, key, binds, stamp, mode, tooBig⟩,
    entries, count, queueEntries, queueBytes, maxPayload4, maxPayload6⟩, arrived)

/-- The first report of a drain is the one its first pull handed up. -/
private theorem reports_first {mem : memory.Memory UM U P Rows Addr} {now : U64} {u next out : Udp UM U P Rows Addr}
    {why : Nr} {p : layer.Pulled Ab} {reports : List Ab}
    (pulled : UdpSendErrorDrainReports mem now u out reports) (owed : u.send_error = some why)
    (pull : (UdpTakes mem).pull u now = ok (p, next)) :
    ∃ report rest, p = .Up report ∧ reports = report :: rest ∧ UdpSendErrorDrainReports mem now next out rest := by
  cases pulled with
  | done free => rw [owed] at free; cases free
  | unfit _ _ _ pull' rest | ipRefusal _ _ _ pull' rest =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (pull.symm.trans pull'))
    exact ⟨_, _, rfl, rfl, rest⟩

/-- The native pull loop after a failed lookup, for whatever reports it pulled. -/
private theorem failure_loop_entries
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (now : U64) :
    ∀ (us : sockets.udp.UdpSockets UM UE U P Rows Addr) (b : Bool) out,
      sockets.upper.SocketSet.report_failed_v6_loop tcp udp us b now = ok out →
      UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now us.udp (drainedSockets out).1.udp ∧
      ∀ reports, UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst now us.udp
          (drainedSockets (U := U) (P := P) out).1.udp reports →
        UdpEntriesNoted udp us (drainedSockets out).1 (udpFailureNotes reports) ∧
        (drainedSockets (U := U) (P := P) out).2 = (b || !(udpFailureNotes reports).isEmpty) := by
  apply sockets.upper.SocketSet.report_failed_v6_loop.fixpoint_induct tcp udp now
    (motive := fun loop => ∀ us b out, loop us b = ok out →
      UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now us.udp (drainedSockets out).1.udp ∧
      ∀ reports, UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst now us.udp
          (drainedSockets (U := U) (P := P) out).1.udp reports →
        UdpEntriesNoted udp us (drainedSockets out).1 (udpFailureNotes reports) ∧
        (drainedSockets (U := U) (P := P) out).2 = (b || !(udpFailureNotes reports).isEmpty))
  · exact Loop.answers_admissible2 _
  · intro loop ih us b out run
    dsimp only at run
    split at run
    · rename_i pending
      obtain ⟨why, err⟩ := Option.isSome_iff_exists.mp pending
      obtain ⟨⟨p, next⟩, pull, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, once⟩ : ∃ had, sockets.udp.pull_once udp.fictionet_layer_udpmemoryMemoryInst us.udp now =
          ok (had, next) := by
        unfold sockets.udp.pull_once
        rw [pull, Std.bind_ok]
        cases p <;> exact ⟨_, rfl⟩
      have moved : UdpEntriesNoted udp us { us with udp := next } [] := .of_udp entries rfl
      -- A pull that hands up something else leaves the entries.
      have plain : (∀ slot, p ≠ .Up (.IpResult (some slot) (.Refused .AddressUnreachable6))) →
          loop { us with udp := next } b = ok out →
          UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now us.udp (drainedSockets out).1.udp ∧
          ∀ reports, UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst now us.udp
              (drainedSockets (U := U) (P := P) out).1.udp reports →
            UdpEntriesNoted udp us (drainedSockets out).1 (udpFailureNotes reports) ∧
            (drainedSockets (U := U) (P := P) out).2 = (b || !(udpFailureNotes reports).isEmpty) := by
        intro other run
        obtain ⟨drain, notes⟩ := ih _ _ _ run
        refine ⟨.step err once drain, fun reports pulled => ?_⟩
        obtain ⟨report, left, rfl, rfl, rest⟩ := reports_first pulled err pull
        obtain ⟨noted, arrived⟩ := notes _ rest
        have skip : udpFailureNotes (report :: left) = udpFailureNotes left := by
          cases report with
          | IpResult handle result =>
            cases handle with
            | none => rfl
            | some slot =>
              cases result with
              | Sent => rfl
              | Refused why' => cases why' with
                | AddressUnreachable6 => exact (other _ rfl).elim
                | _ => rfl
          | _ => rfl
        rw [skip]
        exact ⟨moved.trans noted, arrived⟩
      cases p with
      | Taken | Nothing => exact plain (fun _ h => by cases h) run
      | Up report =>
        cases report with
        | IpResult handle result =>
          cases handle with
          | none => exact plain (fun _ h => by cases h) run
          | some slot =>
            cases result with
            | Sent => exact plain (fun _ h => by cases h) run
            | Refused refusal =>
              cases refusal with
              | AddressUnreachable6 =>
                obtain ⟨noted, note, sameUdp, written⟩ := udp_note_icmp_noted entries { us with udp := next }
                  slot fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6
                obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
                obtain rfl := Library.ok_inj (note.symm.trans read)
                obtain ⟨drain, notes⟩ := ih _ _ _ run
                rw [sameUdp] at drain notes
                refine ⟨.step err once drain, fun reports pulled => ?_⟩
                obtain ⟨_, left, same_, rfl, rest⟩ := reports_first pulled err pull
                cases same_
                obtain ⟨entriesNoted, arrived⟩ := notes _ rest
                exact ⟨(moved.trans written).trans entriesNoted, by rw [arrived]; simp [udpFailureNotes]⟩
              | _ => exact plain (fun _ h => by cases h) run
        | _ => exact plain (fun _ h => by cases h) run
    · rename_i empty
      have free : us.udp.send_error = none := by simpa [core.option.Option.is_some] using empty
      cases Library.ok_inj run
      refine ⟨.done free, fun reports pulled => ?_⟩
      have none_ : reports = [] := by
        generalize (drainedSockets _).1.udp = last at pulled
        cases pulled with
        | done _ => rfl
        | unfit owed | ipRefusal owed => rw [free] at owed; cases owed
      subst none_
      exact ⟨.of_udp entries rfl, by simp [udpFailureNotes, drainedSockets]⟩

/-- The native `failed_v6` of the socket layer: TCP's, UDP's, then the pulls. The
entries take one note for each `AddressUnreachable6` pulled, whatever was owed
before. `arrived_changed` is set when there was one. -/
theorem socket_failed_v6_entries
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : Socks} {now token : U64}
    (run : (socketUpper tcp udp).failed_v6 before now token = ok after) :
    ∃ marked, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp now token = ok marked ∧
      UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now marked after.udp.udp ∧
      ∀ reports, UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst now marked
          after.udp.udp reports →
        UdpEntriesNoted udp before.udp after.udp (udpFailureNotes reports) ∧
        after.arrived_changed = (before.arrived_changed || !(udpFailureNotes reports).isEmpty) := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp before now token = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨marked, step, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨drain, notes⟩ := failure_loop_entries tcp udp entries now _ _ out loop
  cases Library.ok_inj run
  refine ⟨marked, step, drain, fun reports pulled => ?_⟩
  obtain ⟨noted, arrived⟩ := notes reports pulled
  have first : UdpEntriesNoted udp before.udp { before.udp with udp := marked } [] := .of_udp entries rfl
  exact ⟨first.trans noted, arrived⟩

end SocketCallbacks

#print axioms socket_arrive_udp_entries
#print axioms socket_failed_v6_entries

end StackGlue.Poll
