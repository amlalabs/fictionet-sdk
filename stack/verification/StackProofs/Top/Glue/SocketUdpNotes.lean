import StackProofs.Top.Glue.SocketIcmp
import StackProofs.Top.Glue.TransportReportDrain
import FictionetStack.Groups.sockets_udp_UdpSockets_rows
import FictionetStack.Groups.sockets_udp_error_of
import FictionetStack.Groups.sockets_udp_UdpSockets_unsent_error
import UdpLayer.Top.Limits
import UdpLayer.Top.Pull
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_once

/-! # One pull of UDP in the typed socket set

The stack takes what UDP's pull hands up. IP's refusal of a datagram a socket queued, and a
datagram UDP drops itself, become that socket's error (`note_error`). Every other answer is dropped
and changes the UDP state alone. -/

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

/-- The sizes UDP's datagrams may have now, for IPv4 and for IPv6: the 8 octets of the header and
the payload. -/
abbrev udpSizes {X M P R AD : Type} (u : fictionet_layer_udp.Udp X M P R AD) : Usize × Usize :=
  (u.size4_max, u.size6_max)

/-- The longest datagram, header included, that goes to `remote` when IP takes `sizes`: IP's size,
or the longest one IP's own length field holds when that is less. -/
def udpLongest (sizes : Usize × Usize) : addresses.Address → Usize
  | .V4 _ => if sizes.1 < fictionet_layer_udp.LENGTH4_MAX then sizes.1 else fictionet_layer_udp.LENGTH4_MAX
  | .V6 _ => if sizes.2 < fictionet_layer_udp.LENGTH6_MAX then sizes.2 else fictionet_layer_udp.LENGTH6_MAX

/-- The error a socket reads for a datagram to `remote` that UDP dropped: the longest that goes when
it no longer fits, and that its addresses do not go when the host gave up its source. -/
def udpUnsentError (sizes : Usize × Usize) (remote : addresses.Address) :
    fictionet_interface_datagrams_with_ports.SendRefusal → sockets.udp.UdpError
  | .DoesNotFit => .Refused (.TooLarge (UScalar.cast .U32 (udpLongest sizes remote)))
  | _ => .Refused .Arguments

private theorem length_read (n : Usize) (small : n.val ≤ 65535) :
    fictionet_interface_datagrams.length n = ok (UScalar.cast .U32 n) := by
  unfold fictionet_interface_datagrams.length
  have top : ¬ n > UScalar.cast .Usize core.num.U32.MAX := by
    have : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
      rcases System.Platform.numBits_eq with bits | bits <;>
        simp [UScalar.cast_val_eq, core.num.U32.MAX, UScalarTy.numBits, bits, U32.rMax]
    scalar_tac
  simp only [lift, Std.bind_ok, top, ↓reduceIte]

theorem udpLongest_le (sizes : Usize × Usize) (remote : addresses.Address) :
    (udpLongest sizes remote).val ≤ 65535 := by
  have four : fictionet_layer_udp.LENGTH4_MAX.val ≤ 65535 := by rw [UdpLayerTop.length4_max_val]; decide
  have six : fictionet_layer_udp.LENGTH6_MAX.val ≤ 65535 := UdpLayerTop.length6_max_val.le
  cases remote <;> (unfold udpLongest; dsimp only; split <;> scalar_tac)

/-- What the stack makes of a datagram UDP dropped. The only proof that unfolds `unsent_error`. -/
theorem unsent_error_eq {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : sockets.udp.UdpSockets UM UE U P Rows Addr)
    (why : fictionet_interface_datagrams_with_ports.SendRefusal) (remote : addresses.Address) :
    sockets.udp.UdpSockets.unsent_error udp s why remote = ok (udpUnsentError (udpSizes s.udp) remote why) := by
  have read := length_read _ (udpLongest_le (udpSizes s.udp) remote)
  unfold sockets.udp.UdpSockets.unsent_error
  cases why with
  | DoesNotFit =>
    cases remote <;>
      · dsimp only [udpUnsentError, udpLongest, udpSizes] at read ⊢
        simp only [Std.bind_ok, Std.uncurry_apply_pair]
        split at read <;> rename_i less <;> simp only [less, ↓reduceIte, Std.bind_ok, read]
  | _ => rfl

/-- The notes the socket layer takes from the reports UDP hands up, in order, while IP takes `sizes`. -/
def udpReportNotes (sizes : Usize × Usize) (reports : List UdpLayerSim.Ab) : List UdpNote :=
  reports.flatMap fun
    | .IpResult (some slot) (.Refused why) => [(slot, udpRefusalError why)]
    | .Unsent slot why remote => [(slot, udpUnsentError sizes remote why)]
    | _ => []

theorem udpReportNotes_append (sizes : Usize × Usize) (first second : List UdpLayerSim.Ab) :
    udpReportNotes sizes (first ++ second) = udpReportNotes sizes first ++ udpReportNotes sizes second :=
  List.flatMap_append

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

/-- From `s` to `s'` the socket layer took `out` as UDP's state, of the same sizes, and noted
`reports`. Nothing else in its UDP part changed. -/
structure UdpSetAfter (s s' : UdpSet) (out : UdpState) (reports : List UdpLayerSim.Ab) : Prop where
  run : udpNoted udp { s with udp := out } (udpReportNotes (udpSizes out) reports) = ok s'
  sizes : udpSizes out = udpSizes s.udp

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
    (reports : List UdpLayerSim.Ab) (sizes : udpSizes out = udpSizes s.udp) :
    ∃ s', UdpSetAfter udp s s' out reports :=
  let ⟨s', run⟩ := udpNoted_returns law _ _
  ⟨s', run, sizes⟩

theorem fields (after : UdpSetAfter udp s s' out reports) :
    s' = { s with udp := out, entries := s'.entries } := udpNoted_fields after.run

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
  suffices all : ∀ (notes : List UdpNote) (a b : UdpSet), udpNoted udp a notes = ok b → R a b from all _ _ _ after.run
  intro notes
  induction notes with
  | nil => intro a b run; cases Library.ok_inj run; exact refl _
  | cons one rest ih =>
    intro a b run
    obtain ⟨mid, first, run⟩ := Library.bind_ok_inv run
    exact trans (note first) (ih mid b run)

/-- No report: nothing changed. -/
theorem nil (s : UdpSet) : UdpSetAfter udp s s s.udp [] := ⟨rfl, rfl⟩

/-- Reports that refuse no socket's datagram: only the UDP state changed. -/
theorem unnoted (quiet : udpReportNotes (udpSizes out) reports = []) (after : UdpSetAfter udp s s' out reports) :
    s' = { s with udp := out } := by
  have run := after.run
  rw [quiet] at run
  exact (Library.ok_inj run).symm

theorem trans (first : UdpSetAfter udp s m out reports) (second : UdpSetAfter udp m s' next more) :
    UdpSetAfter udp s s' next (reports ++ more) := by
  have sizes : udpSizes next = udpSizes out := by rw [second.sizes, first.udp_eq]
  refine ⟨?_, sizes.trans first.sizes⟩
  rw [udpReportNotes_append, udpNoted_append]
  have moved := udpNoted_other_udp (udp := udp) (udpReportNotes (udpSizes out) reports) { s with udp := out } next
  rw [first.run, Std.bind_ok] at moved
  rw [show ({ s with udp := next } : UdpSet) = { ({ s with udp := out } : UdpSet) with udp := next } from rfl,
    sizes, moved, Std.bind_ok, ← sizes]
  exact second.run

end UdpSetAfter

/-- One native pull of the set: UDP's pull, then what it dropped or was refused noted. -/
theorem pull_once_eq (s : UdpSet) (now : U64) :
    sockets.udp.UdpSockets.pull_once udp s now = (do
      let (p, out) ← (UdpTakes).pull s.udp now
      let s' ← udpNoted udp { s with udp := out } (udpReportNotes (udpSizes out) (pulledReports p))
      ok (pullAnswers p, s')) := by
  unfold sockets.udp.UdpSockets.pull_once
  change ((UdpTakes).pull s.udp now >>= _) = _
  congr 1; funext ⟨p, out⟩
  cases p with
  | Nothing | Taken =>
    simp only [uncurry_apply_pair, pulledReports, udpReportNotes, List.flatMap_nil, udpNoted_nil, Std.bind_ok,
      pullAnswers]
  | Up report =>
    rcases report with _ | _ | _ | _ | _ | _ | ⟨_ | slot, _ | why⟩ | _ | _ | _ <;>
      simp only [uncurry_apply_pair, udp_error_of_eq, unsent_error_eq, pulledReports, udpReportNotes, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, udpNoted_nil, udpNoted_one, Std.bind_ok, pullAnswers]

theorem pull_once_of_pull
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (s : UdpSet) {now : U64} {p : layer.Pulled UdpLayerSim.Ab} {out : UdpState}
    (pull : (UdpTakes).pull s.udp now = ok (p, out)) :
    ∃ s', sockets.udp.UdpSockets.pull_once udp s now = ok (pullAnswers p, s') ∧
      UdpSetAfter udp s s' out (pulledReports p) := by
  obtain ⟨s', noted⟩ := UdpSetAfter.returns law s out (pulledReports p) (UdpLayerTop.udp_pull_keeps_host _ pull).sizes
  refine ⟨s', ?_, noted⟩
  rw [pull_once_eq, pull, Std.bind_ok, uncurry_apply_pair]
  rw [noted.run, Std.bind_ok]

/-- A pull that refuses no socket's datagram, with no law of the entries. -/
theorem pull_once_unnoted (s : UdpSet) {now : U64} {p : layer.Pulled UdpLayerSim.Ab} {out : UdpState}
    (pull : (UdpTakes).pull s.udp now = ok (p, out)) (quiet : udpReportNotes (udpSizes out) (pulledReports p) = []) :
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
  have after : UdpSetAfter udp s _ out (pulledReports p) := ⟨noted, (UdpLayerTop.udp_pull_keeps_host _ pull).sizes⟩
  have same := after.udp_eq
  subst same
  exact ⟨p, pull, rfl, after⟩

end

#print axioms pull_once_eq
#print axioms pull_once_of_pull
#print axioms pull_once_inv

end StackGlue
