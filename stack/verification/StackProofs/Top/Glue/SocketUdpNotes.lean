import StackProofs.Top.Glue.SocketIcmp
import StackProofs.Top.Glue.TransportReportDrain
import FictionetStack.Groups.sockets_udp_UdpSockets_rows
import FictionetStack.Groups.sockets_udp_error_of
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_once

/-! # One pull of UDP in the typed socket set

The stack takes what UDP's pull hands up. IP's refusal of a datagram a socket queued becomes that
socket's error (`note_error`). Every other answer is dropped and changes the UDP state alone. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

/-- A row and the error noted for it. -/
abbrev UdpNote := Usize × sockets.udp.UdpError

/-- The error a socket reads for IP's refusal `why`. A failed IPv6 lookup is the ICMPv6 message
RFC 4861 section 7.2.2 names. -/
def udpRefusalError : fictionet_interface_datagrams.SendRefusal → sockets.udp.UdpError
  | .AddressUnreachable6 => .Icmp fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6
  | why => .Refused why

theorem udp_error_of_eq (why : fictionet_interface_datagrams.SendRefusal) :
    sockets.udp.error_of why = ok (udpRefusalError why) := by
  cases why <;> rfl

/-- The notes the socket layer takes from the reports UDP hands up, in order. -/
def udpReportNotes (reports : List UdpLayerSim.Ab) : List UdpNote :=
  reports.flatMap fun
    | .IpResult (some slot) (.Refused why) => [(slot, udpRefusalError why)]
    | _ => []

theorem udpReportNotes_append (first second : List UdpLayerSim.Ab) :
    udpReportNotes (first ++ second) = udpReportNotes first ++ udpReportNotes second := List.flatMap_append

/-- What a pull handed up. -/
def pulledReports : layer.Pulled UdpLayerSim.Ab → List UdpLayerSim.Ab
  | .Up report => [report]
  | _ => []

/-- Whether a pull answered something. -/
def pullAnswers : layer.Pulled UdpLayerSim.Ab → Bool
  | .Nothing => false
  | _ => true

section

variable {UM UE U P Rows Addr : Type}
variable (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "UdpSet" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "UdpTakes" =>
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    udp.fictionet_layer_udpmemoryMemoryInst

/-- The native `note_error` for each note, in order. -/
def udpNoted (s : UdpSet) (notes : List UdpNote) : Result UdpSet :=
  notes.foldlM (fun s note => sockets.udp.UdpSockets.note_error udp s note.1 note.2) s

/-- From `s` to `s'` the socket layer took `out` as UDP's state and noted `reports`. Nothing else
in its UDP part changed. -/
def UdpSetAfter (s s' : UdpSet) (out : UdpState) (reports : List UdpLayerSim.Ab) : Prop :=
  udpNoted udp { s with udp := out } (udpReportNotes reports) = ok s'

variable {udp}

/-- `note_error` writes the entries alone. -/
theorem note_error_fields {s s' : UdpSet} {slot : Usize} {error : sockets.udp.UdpError}
    (run : sockets.udp.UdpSockets.note_error udp s slot error = ok s') :
    s' = { s with entries := s'.entries } := by
  unfold sockets.udp.UdpSockets.note_error at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨o, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => cases Library.ok_inj run; rfl
  | some e =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run <;> (cases Library.ok_inj run; rfl)

/-- `note_error` reads the entries alone. -/
theorem note_error_other_udp (s : UdpSet) (u : UdpState) (slot : Usize) (error : sockets.udp.UdpError) :
    sockets.udp.UdpSockets.note_error udp { s with udp := u } slot error =
      (do let s' ← sockets.udp.UdpSockets.note_error udp s slot error; ok { s' with udp := u }) := by
  unfold sockets.udp.UdpSockets.note_error
  simp only [Std.bind_assoc]
  congr 1; funext ⟨_, _⟩
  simp only [uncurry_apply_pair, Std.bind_assoc]
  congr 1; funext ⟨o, _⟩
  cases o with
  | none => simp only [uncurry_apply_pair, Std.bind_ok]
  | some e => cases state : e.state <;> simp [uncurry_apply_pair, state]

theorem udpNoted_fields {notes : List UdpNote} : ∀ {s s' : UdpSet}, udpNoted udp s notes = ok s' →
    s' = { s with entries := s'.entries } := by
  induction notes with
  | nil => intro s s' run; cases Library.ok_inj run; rfl
  | cons note rest ih =>
    intro s s' run
    obtain ⟨mid, one, run⟩ := Library.bind_ok_inv (show (do
      let m ← sockets.udp.UdpSockets.note_error udp s note.1 note.2; udpNoted udp m rest) = ok s' from run)
    have first := note_error_fields one
    have last := ih run
    rw [last, first]

theorem udpNoted_other_udp (notes : List UdpNote) : ∀ (s : UdpSet) (u : UdpState),
    udpNoted udp { s with udp := u } notes =
      (do let s' ← udpNoted udp s notes; ok { s' with udp := u }) := by
  induction notes with
  | nil => intro s u; simp [udpNoted, pure]
  | cons note rest ih =>
    intro s u
    change (do let m ← sockets.udp.UdpSockets.note_error udp { s with udp := u } note.1 note.2
               udpNoted udp m rest) =
      (do let s' ← (do let m ← sockets.udp.UdpSockets.note_error udp s note.1 note.2; udpNoted udp m rest)
          ok { s' with udp := u })
    rw [note_error_other_udp]
    refine (Std.bind_assoc _ _ _).trans (Eq.trans ?_ (Std.bind_assoc _ _ _).symm)
    congr 1; funext m
    rw [Std.bind_ok]
    exact ih m u

theorem udpNoted_append (first second : List UdpNote) (s : UdpSet) :
    udpNoted udp s (first ++ second) = (do let m ← udpNoted udp s first; udpNoted udp m second) :=
  List.foldlM_append

theorem udpNoted_nil (s : UdpSet) : udpNoted udp s [] = ok s := rfl

theorem udpNoted_one (s : UdpSet) (slot : Usize) (error : sockets.udp.UdpError) :
    udpNoted udp s [(slot, error)] = sockets.udp.UdpSockets.note_error udp s slot error := by
  show (do let m ← sockets.udp.UdpSockets.note_error udp s slot error; ok m) = _
  exact Std.bind_pure _

/-- `note_error` returns for lawful entries. -/
theorem udpNoted_returns
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (notes : List UdpNote) :
    ∀ s : UdpSet, ∃ s', udpNoted udp s notes = ok s' := by
  induction notes with
  | nil => exact fun s => ⟨s, rfl⟩
  | cons note rest ih =>
    intro s
    obtain ⟨_, _, _, one, _⟩ := socket_note_error_eq udp law s note.1 note.2
    obtain ⟨s', run⟩ := ih _
    refine ⟨s', ?_⟩
    change (do let m ← sockets.udp.UdpSockets.note_error udp s note.1 note.2; udpNoted udp m rest) = ok s'
    rw [one, Std.bind_ok]
    exact run

namespace UdpSetAfter

variable {s m s' : sockets.udp.UdpSockets UM UE U P Rows Addr}
  {out next : fictionet_layer_udp.Udp UM U P Rows Addr} {reports more : List UdpLayerSim.Ab}

theorem returns
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (s : UdpSet) (out : UdpState)
    (reports : List UdpLayerSim.Ab) : ∃ s', UdpSetAfter udp s s' out reports :=
  udpNoted_returns law _ _

theorem fields (after : UdpSetAfter udp s s' out reports) :
    s' = { s with udp := out, entries := s'.entries } := udpNoted_fields after

theorem udp_eq (after : UdpSetAfter udp s s' out reports) : s'.udp = out := by rw [after.fields]
theorem set_eq (after : UdpSetAfter udp s s' out reports) : s'.set = s.set := by rw [after.fields]
theorem count_eq (after : UdpSetAfter udp s s' out reports) : s'.count = s.count := by rw [after.fields]
theorem queue_entries_eq (after : UdpSetAfter udp s s' out reports) : s'.queue_entries = s.queue_entries := by
  rw [after.fields]
theorem queue_bytes_eq (after : UdpSetAfter udp s s' out reports) : s'.queue_bytes = s.queue_bytes := by
  rw [after.fields]
theorem payload4_max_eq (after : UdpSetAfter udp s s' out reports) : s'.payload4_max = s.payload4_max := by
  rw [after.fields]
theorem payload6_max_eq (after : UdpSetAfter udp s s' out reports) : s'.payload6_max = s.payload6_max := by
  rw [after.fields]

/-- A relation every `note_error` keeps holds from the set with UDP's new state to the set after. -/
theorem frame {R : UdpSet → UdpSet → Prop} (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (note : ∀ {s s' : UdpSet} {slot error}, sockets.udp.UdpSockets.note_error udp s slot error = ok s' → R s s')
    {s s' : UdpSet} {out : UdpState} {reports : List UdpLayerSim.Ab} (after : UdpSetAfter udp s s' out reports) :
    R { s with udp := out } s' := by
  suffices all : ∀ (notes : List UdpNote) (a b : UdpSet), udpNoted udp a notes = ok b → R a b from all _ _ _ after
  intro notes
  induction notes with
  | nil => intro a b run; cases Library.ok_inj run; exact refl _
  | cons one rest ih =>
    intro a b run
    obtain ⟨mid, first, run⟩ := Library.bind_ok_inv run
    exact trans (note first) (ih mid b run)

/-- No report: only the UDP state changed. -/
theorem nil (s : UdpSet) (out : UdpState) : UdpSetAfter udp s { s with udp := out } out [] := rfl

/-- Reports that refuse no socket's datagram: only the UDP state changed. -/
theorem unnoted (quiet : udpReportNotes reports = []) (after : UdpSetAfter udp s s' out reports) :
    s' = { s with udp := out } := by
  unfold UdpSetAfter at after
  rw [quiet] at after
  exact (Library.ok_inj after).symm

theorem trans (first : UdpSetAfter udp s m out reports) (second : UdpSetAfter udp m s' next more) :
    UdpSetAfter udp s s' next (reports ++ more) := by
  unfold UdpSetAfter at *
  rw [udpReportNotes_append, udpNoted_append]
  have moved := udpNoted_other_udp (udp := udp) (udpReportNotes reports) { s with udp := out } next
  rw [first, Std.bind_ok] at moved
  rw [show ({ s with udp := next } : UdpSet) = { ({ s with udp := out } : UdpSet) with udp := next } from rfl,
    moved, Std.bind_ok]
  exact second

/-- The notes do not read the UDP state the set had. -/
theorem of_other_udp (after : UdpSetAfter udp { s with udp := next } s' out reports) :
    UdpSetAfter udp s s' out reports := after

end UdpSetAfter

/-- One native pull of the set: UDP's pull, then its refusal noted. -/
theorem pull_once_eq (s : UdpSet) (now : U64) :
    sockets.udp.UdpSockets.pull_once udp s now = (do
      let (p, out) ← (UdpTakes).pull s.udp now
      let s' ← udpNoted udp { s with udp := out } (udpReportNotes (pulledReports p))
      ok (pullAnswers p, s')) := by
  unfold sockets.udp.UdpSockets.pull_once
  change ((UdpTakes).pull s.udp now >>= _) = _
  congr 1; funext ⟨p, out⟩
  cases p with
  | Nothing | Taken =>
    simp only [uncurry_apply_pair, pulledReports, udpReportNotes, List.flatMap_nil, udpNoted_nil, Std.bind_ok,
      pullAnswers]
  | Up report =>
    rcases report with _ | _ | _ | _ | _ | _ | ⟨_ | slot, _ | why⟩ | _ | _ <;>
      simp only [uncurry_apply_pair, udp_error_of_eq, pulledReports, udpReportNotes, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, udpNoted_nil, udpNoted_one, Std.bind_ok, pullAnswers]

theorem pull_once_of_pull
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (s : UdpSet) {now : U64} {p : layer.Pulled UdpLayerSim.Ab} {out : UdpState}
    (pull : (UdpTakes).pull s.udp now = ok (p, out)) :
    ∃ s', sockets.udp.UdpSockets.pull_once udp s now = ok (pullAnswers p, s') ∧
      UdpSetAfter udp s s' out (pulledReports p) := by
  obtain ⟨s', noted⟩ := UdpSetAfter.returns law s out (pulledReports p)
  refine ⟨s', ?_, noted⟩
  rw [pull_once_eq, pull, Std.bind_ok, uncurry_apply_pair]
  rw [show udpNoted udp { s with udp := out } (udpReportNotes (pulledReports p)) = ok s' from noted,
    Std.bind_ok]

/-- A pull that refuses no socket's datagram, with no law of the entries. -/
theorem pull_once_unnoted (s : UdpSet) {now : U64} {p : layer.Pulled UdpLayerSim.Ab} {out : UdpState}
    (pull : (UdpTakes).pull s.udp now = ok (p, out)) (quiet : udpReportNotes (pulledReports p) = []) :
    sockets.udp.UdpSockets.pull_once udp s now = ok (pullAnswers p, { s with udp := out }) := by
  rw [pull_once_eq, pull, Std.bind_ok, uncurry_apply_pair, quiet, udpNoted_nil, Std.bind_ok]

theorem pull_once_inv {s s' : UdpSet} {now : U64} {had : Bool}
    (run : sockets.udp.UdpSockets.pull_once udp s now = ok (had, s')) :
    ∃ p, (UdpTakes).pull s.udp now = ok (p, s'.udp) ∧ had = pullAnswers p ∧
      UdpSetAfter udp s s' s'.udp (pulledReports p) := by
  rw [pull_once_eq] at run
  obtain ⟨⟨p, out⟩, pull, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, noted, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have same : _ = out := UdpSetAfter.udp_eq noted
  subst same
  exact ⟨p, pull, rfl, noted⟩

end

#print axioms pull_once_eq
#print axioms pull_once_of_pull
#print axioms pull_once_inv

end StackGlue
