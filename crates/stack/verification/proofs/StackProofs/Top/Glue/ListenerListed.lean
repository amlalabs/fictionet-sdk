import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicReachedSettingsTags

/-! # `accept` hands over a socket of the listener's list

`Listed` is the list as the table has it: each socket names the one after it. The walk of `accept` may make sockets of it
listen again, and that leaves which one comes next (`tcp_listen_next_of`). So the socket it hands over is on the list that
was there before (`MadeRun.listed`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- `h` is one of the first `most` sockets of the list that begins with `first`. -/
inductive Listed (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks) :
    (first : Option sockets.TcpHandle) → (most : Nat) → (h : sockets.TcpHandle) → Prop where
  | here {h : sockets.TcpHandle} {most : Nat} : Listed tcp table (some h) (most + 1) h
  | after {before h : sockets.TcpHandle} {next : Option sockets.TcpHandle} {most : Nat}
      (follows : sockets.tcp_calls.TcpSockets.next_of tcp table before = ok next) (rest : Listed tcp table next most h) :
      Listed tcp table (some before) (most + 1) h

/-- Each socket of the list has a tag other than 0, when the first has one. -/
theorem Listed.tagged {table : TcpSocks} (tagged : TcpNamedTagged tcp table) {first : Option sockets.TcpHandle} {most : Nat}
    {h : sockets.TcpHandle} (listed : Listed tcp table first most h) (minted : ∀ k, first = some k → k.tag ≠ 0#u64) :
    h.tag ≠ 0#u64 := by
  induction listed with
  | here => exact minted _ rfl
  | after follows _ ih => exact ih fun _ is => tagged.next_of (is ▸ follows)

/-- The list is read from which socket comes after which. -/
theorem Listed.of_same {a b : TcpSocks} {first : Option sockets.TcpHandle} {most : Nat} {h : sockets.TcpHandle}
    (same : ∀ k, sockets.tcp_calls.TcpSockets.next_of tcp b k = sockets.tcp_calls.TcpSockets.next_of tcp a k)
    (listed : Listed tcp b first most h) : Listed tcp a first most h := by
  induction listed with
  | here => exact .here
  | after follows _ ih => exact .after (same _ ▸ follows) ih

/-- The entry has the tag it had, and the same socket after it. -/
private abbrev NextKept (e e' : sockets.TcpEntry) : Prop := e'.tag = e.tag ∧ e'.next = e.next

private theorem nextKept_trans (a b c : sockets.TcpEntry) (one : NextKept a b) (two : NextKept b c) : NextKept a c :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

section

variable (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include law

private theorem nextKept_written {start a b : TcpSocks} {entries : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {slot : Usize} {next : Option sockets.TcpEntry}
    (kept : TcpEntriesRel tcp NextKept start a)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back))
    (wrote : b.entries = back (entries.set_opt slot next))
    (same : ∀ old, entries[slot]? = some old → ∀ new, next = some new → NextKept old new) : TcpEntriesRel tcp NextKept start b :=
  kept.trans nextKept_trans (tcp_entry_written law (fun _ => ⟨rfl, rfl⟩) lent wrote same)

private theorem nextKept_frame (start : TcpSocks) : TcpPollFrame tcp (TcpEntriesRel tcp NextKept start) where
  same kept same := by
    unfold TcpEntriesRel
    rw [same]
    exact kept
  forgot rooms kept := kept.trans nextKept_trans fun es read => by
    obtain ⟨_, new, was, now, length, same⟩ := rooms.read law
    cases Library.ok_inj (was.symm.trans read)
    refine ⟨new, now, length, fun i e e' here here' => ?_⟩
    obtain ⟨_, at_, rfl⟩ := same i.val e' here'
    cases at_.symm.trans here
    exact ⟨rfl, rfl⟩
  unwritten kept lent wrote := nextKept_written law kept lent wrote fun _ _ _ no => nomatch no
  reported kept lent here wrote := nextKept_written law kept lent wrote fun _ there _ is => by
    cases here.symm.trans there; cases is; exact ⟨rfl, rfl⟩
  freed kept _ lent here wrote := nextKept_written law kept lent wrote fun _ there _ is => by
    cases here.symm.trans there; cases is; exact ⟨rfl, rfl⟩

/-- To listen leaves which socket comes after which. -/
theorem tcp_listen_next_of {a b : TcpSocks} {handle : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint} {answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp a handle endpoint = ok (answer, b)) (h : sockets.TcpHandle) :
    sockets.tcp_calls.TcpSockets.next_of tcp b h = sockets.tcp_calls.TcpSockets.next_of tcp a h := by
  obtain ⟨es, _, read, -⟩ := law a.entries
  have start : TcpEntriesRel tcp NextKept a a := fun es read =>
    ⟨es, read, rfl, fun _ _ _ one two => by cases one.symm.trans two; exact ⟨rfl, rfl⟩⟩
  obtain ⟨es', read', length, same⟩ := (nextKept_frame law a).listen
    (fun _ _ _ _ _ _ _ _ _ _ kept lent here wrote => nextKept_written law kept lent wrote fun _ there _ is => by
      cases here.symm.trans there; cases is; exact ⟨rfl, rfl⟩) run start es read
  simp only [sockets.tcp_calls.TcpSockets.next_of, sockets.tcp.TcpSockets.row_of, lift, read, read', core.slice.Slice.get,
    Std.bind_ok]
  generalize UScalar.cast .Usize h.row = slot
  have both := same slot
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val] at both ⊢
  by_cases inside : slot.val < es.val.length
  · have inside' : slot.val < es'.val.length := inside.trans_eq length.symm
    obtain ⟨tag, next⟩ := both _ _ (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem inside')
    simp only [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem inside', tag]
    split <;> simp [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem inside', next]
  · simp [List.getElem?_eq_none (not_lt.mp inside), List.getElem?_eq_none (length.trans_le (not_lt.mp inside))]

/-- The walk of `accept` ends on a socket of the list it began on. -/
theorem MadeRun.listed {ss last : Socks} {at_ : sockets.ListenEndpoint} {before here before' : Option sockets.TcpHandle}
    {left : Usize} {refused : Bool} {h : sockets.TcpHandle}
    (run : MadeRun tcp udp at_ ss before here left refused (.Ok (some (before', h))) last) :
    Listed tcp ss.tcp here left.val h := by
  generalize is : core.result.Result.Ok (some (before', h)) = answer at run
  induction run with
  | end_ => split at is <;> cases is
  | stale => cases is
  | made some_ => cases is; obtain ⟨_, left⟩ := Nat.exists_eq_succ_of_ne_zero some_.ne'; exact left ▸ .here
  | waits one _ _ follows _ ih => exact one ▸ .after follows (ih is)
  | again one _ _ listen follows _ ih =>
    have same := tcp_listen_next_of law listen
    exact one ▸ .after (same _ ▸ follows) ((ih is).of_same same)

end

/-- A fill writes the list of the listener alone. -/
private theorem FillRun.keeps {ss last : Socks} {listener kept : sockets.listener.Listening}
    (run : FillRun tcp udp ss listener last kept) :
    kept = { listener with first := kept.first, last := kept.last, held := kept.held } := by
  induction run with
  | whole | refused => rfl
  | socket _ _ _ _ _ ih => exact ih

/-- So does `accept`: the listener keeps its endpoint, its backlog, its buffers and its options. -/
theorem AcceptRun.keeps {ss last : Socks} {listener kept : sockets.listener.Listening} {answer}
    (run : AcceptRun tcp udp ss listener answer last kept) :
    kept = { listener with first := kept.first, last := kept.last, held := kept.held } := by
  cases run with
  | refused => rfl
  | none _ fill => exact fill.keeps
  | client _ unlink fill => cases unlink; exact fill.keeps

end StackGlue.Poll
