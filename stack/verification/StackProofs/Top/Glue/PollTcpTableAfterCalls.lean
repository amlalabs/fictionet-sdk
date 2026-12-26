import StackProofs.Effect.Sockets.TcpOpen
import StackProofs.Top.Glue.PollTcpTableRanPull

/-! # The table after the host calls of an open

An open takes reports and asks OPENs until one is answered with a name (`TcpOpenCalls`), and its table keeps the
reports taken and nothing else (`TcpTableAfter`). Both go through a run step by step: first these calls, then those. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpError TcpHostCall TcpHostAnswer TcpName)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {one mid two : sockets.tcp.TcpSockets TM TE B G C O} {es es1 es2 : Slice sockets.TcpEntry}

local notation "HostCalls" => List (TcpSettleCall × TcpSettleAnswer)

/-- The table `two`, whose entries are `es2`, keeps what the table `one`, whose entries are `es`, held, and each
entry the reports for it among `calls`. -/
structure TcpTableAfter (tcp : sockets.TcpMemory TM TE B G C O) (one : sockets.tcp.TcpSockets TM TE B G C O)
    (es : Slice sockets.TcpEntry) (calls : HostCalls) (two : sockets.tcp.TcpSockets TM TE B G C O)
    (es2 : Slice sockets.TcpEntry) : Prop where
  set : two.set = one.set
  count : two.count = one.count
  now : two.now = one.now
  epoch : two.epoch = one.epoch
  read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es2
  length : es2.length = es.length
  entry : ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e → es2[j]? = some (tcpEntryAfterCalls j e calls)

/-- Calls that take no report leave the entries. -/
theorem TcpTableAfter.of_same {calls : HostCalls}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (answered : ∀ c ∈ calls, ∃ answer, c.2 = .inl answer) (entries : two.entries = one.entries := by rfl)
    (set : two.set = one.set := by rfl) (count : two.count = one.count := by rfl) (now : two.now = one.now := by rfl)
    (epoch : two.epoch = one.epoch := by rfl) : TcpTableAfter tcp one es calls two es where
  set; count; now; epoch
  read := by rw [entries]; exact read
  length := rfl
  entry j e here := by
    rw [tcpEntryAfterCalls_of_no_reports j e fun c mem _ is => by
      obtain ⟨_, answer⟩ := answered c mem
      cases is.symm.trans answer]
    exact here

theorem TcpTableAfter.refl (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es) :
    TcpTableAfter tcp one es [] one es := .of_same read (List.forall_mem_nil _)

theorem TcpTableAfter.trans {calls more : HostCalls} (first : TcpTableAfter tcp one es calls mid es1)
    (then_ : TcpTableAfter tcp mid es1 more two es2) : TcpTableAfter tcp one es (calls ++ more) two es2 where
  set := then_.set.trans first.set
  count := then_.count.trans first.count
  now := then_.now.trans first.now
  epoch := then_.epoch.trans first.epoch
  read := then_.read
  length := then_.length.trans first.length
  entry j e here := by rw [tcpEntryAfterCalls_append]; exact then_.entry j _ (first.entry j e here)

/-- A host call of `listen` or `connect` that opened nothing: a pull, one of the OPENs `asks` that was refused, or,
where `aborts` holds, an ABORT of the row `slot`. -/
inductive TcpUnopened (asks : TcpHostCall → Prop) (slot : Usize) (aborts : Prop) :
    TcpSettleCall × TcpSettleAnswer → Prop where
  | pull (pulled) : TcpUnopened asks slot aborts (.inr (.inr ()), .inr (.inr pulled))
  | refused {call : TcpHostCall} (asked : asks call) (error) :
    TcpUnopened asks slot aborts (.inl (call, tcpNoOctets), .inl (.Refused error, []))
  | abort (may : aborts) (number) {answer} (said : answer = .Taken ∨ ∃ error, answer = .Refused error) :
    TcpUnopened asks slot aborts (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (answer, []))

variable {asks more : TcpHostCall → Prop} {slot : Usize} {aborts aborts' : Prop} {ε : Type}

theorem tcpUnopened_iff {c : TcpSettleCall × TcpSettleAnswer} : TcpUnopened asks slot True c ↔
    (∃ pulled, c = (.inr (.inr ()), .inr (.inr pulled))) ∨
    (∃ call error, asks call ∧ c = (.inl (call, tcpNoOctets), .inl (.Refused error, []))) ∨
    ∃ number answer, (answer = .Taken ∨ ∃ error, answer = .Refused error) ∧
      c = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (answer, [])) := by
  constructor
  · rintro (pulled | ⟨asked, error⟩ | ⟨-, number, said⟩)
    · exact .inl ⟨pulled, rfl⟩
    · exact .inr (.inl ⟨_, error, asked, rfl⟩)
    · exact .inr (.inr ⟨number, _, said, rfl⟩)
  · rintro (⟨pulled, rfl⟩ | ⟨_, error, asked, rfl⟩ | ⟨number, _, said, rfl⟩)
    · exact .pull pulled
    · exact .refused asked error
    · exact .abort trivial number said

theorem TcpUnopened.mono (sub : ∀ call, asks call → more call) (may : aborts → aborts')
    {c : TcpSettleCall × TcpSettleAnswer} (unopened : TcpUnopened asks slot aborts c) : TcpUnopened more slot aborts' c := by
  cases unopened with
  | pull pulled => exact .pull pulled
  | refused asked error => exact .refused (sub _ asked) error
  | abort is number said => exact .abort (may is) number said

/-- The host calls of an open of the row `slot`: none of them opened anything, but for the last one where the open was
answered with a name. -/
def TcpOpenCalls (asks : TcpHostCall → Prop) (slot : Usize) (aborts : Prop) (calls : HostCalls) :
    core.result.Result TcpName ε → Prop
  | .Ok nm => nm.row = slot ∧ ∃ call pre, asks call ∧
      calls = pre ++ [(.inl (call, tcpNoOctets), .inl (.Named nm, []))] ∧ ∀ c ∈ pre, TcpUnopened asks slot aborts c
  | .Err _ => ∀ c ∈ calls, TcpUnopened asks slot aborts c

/-- One OPEN. -/
theorem TcpOpenCalls.of_answer {call : TcpHostCall} {said : TcpHostAnswer} (asked : asks call)
    (answered : (∃ generation, said = .Named { row := slot, generation }) ∨ ∃ e, said = .Refused e) :
    TcpOpenCalls asks slot aborts [(.inl (call, tcpNoOctets), .inl (said, []))] (StackEffect.openAnswer said) := by
  rcases answered with ⟨_, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨rfl, call, [], asked, rfl, List.forall_mem_nil _⟩
  · exact List.forall_mem_singleton.mpr (.refused asked e)

theorem TcpOpenCalls.after {first rest : HostCalls} {answer : core.result.Result TcpName ε}
    (before : ∀ c ∈ first, TcpUnopened asks slot aborts c) (made : TcpOpenCalls asks slot aborts rest answer) :
    TcpOpenCalls asks slot aborts (first ++ rest) answer := by
  cases answer with
  | Ok nm =>
    obtain ⟨row, call, pre, asked, rfl, unopened⟩ := made
    exact ⟨row, call, first ++ pre, asked, (List.append_assoc ..).symm, List.forall_mem_append.mpr ⟨before, unopened⟩⟩
  | Err _ => exact List.forall_mem_append.mpr ⟨before, made⟩

theorem TcpOpenCalls.mono (sub : ∀ call, asks call → more call) (may : aborts → aborts') {calls : HostCalls}
    {answer : core.result.Result TcpName ε} (made : TcpOpenCalls asks slot aborts calls answer) :
    TcpOpenCalls more slot aborts' calls answer := by
  cases answer with
  | Ok nm =>
    obtain ⟨row, call, pre, asked, is, unopened⟩ := made
    exact ⟨row, call, pre, sub call asked, is, fun c mem => (unopened c mem).mono sub may⟩
  | Err _ => exact fun c mem => (made c mem).mono sub may

end StackGlue.Poll
