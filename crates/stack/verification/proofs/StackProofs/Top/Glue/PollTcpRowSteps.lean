import StackProofs.Effect.Sockets.TcpGive
import StackProofs.Effect.Sockets.TcpGiveUp
import StackProofs.Effect.Sockets.TcpNameAt
import StackProofs.Effect.Sockets.TcpOpen
import StackProofs.Effect.Sockets.TcpSetOptions
import TcpLayer.Top.Calls.OpenPassive
import TcpLayer.Top.Join.HostCallOthers

/-! # A call on one socket, step by step

`listen`, `set_options`, `remove` and `release` of a socket are made of a few steps: a call of TCP about the socket's row,
a write of its entry, and the pull of the reports. So what each of these keeps (`TcpStepsKeep`), the calls keep. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {at_ : Usize}

local notation "Table" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- What a call on the socket at `at_` asks of TCP. -/
inductive TcpRowStep (tcp : sockets.TcpMemory TM TE B G C O) (at_ : Usize)
    (host next : fictionet_layer_tcp.Tcp TM B G C O) : Prop
  | called {now call answer} (row : TcpTop.rowOfCall call = some at_)
      (ran : fictionet_layer_tcp.Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst host now call = ok (answer, next))
  | aborted {now said}
      (ran : fictionet_layer_tcp.stream.Tcp.abort_at tcp.fictionet_layer_tcpmemoryMemoryInst host now at_ = ok (said, next))
  | settled {did} (ran : StackEffect.TcpSettled tcp host at_ did next)
  | gaveBack (ran : StackEffect.TcpGaveBack tcp host at_ next)

/-- The marks of the table that a room rests on: these steps leave them, or say that the table was touched. -/
structure TcpMarksOn (s b : Table) : Prop where
  epoch : b.epoch = s.epoch
  given : b.room_given = s.room_given
  touched : s.touched = true → b.touched = true

/-- `R` stands over each step of a call on the socket at `at_`. -/
structure TcpStepsKeep (tcp : sockets.TcpMemory TM TE B G C O) (at_ : Usize) (R : Table → Table → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {a b c}, R a b → R b c → R a c
  pulled : ∀ {s b now more}, sockets.tcp.TcpSockets.pull_reports tcp s now = ok (more, b) → R s b
  asked : ∀ {s b}, TcpRowStep tcp at_ s.host b.host → b.entries = s.entries → TcpMarksOn s b → R s b
  wrote : ∀ {s b es back next}, tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back) →
    b.entries = back (es.set_opt at_ next) → b.host = s.host → TcpMarksOn s b → R s b

namespace TcpStepsKeep

variable {R : sockets.tcp.TcpSockets TM TE B G C O → sockets.tcp.TcpSockets TM TE B G C O → Prop}
  (keep : TcpStepsKeep tcp at_ R) {s b : sockets.tcp.TcpSockets TM TE B G C O}
include keep

theorem leave (run : sockets.tcp.TcpSockets.leave tcp s at_ = ok b) : R s b := by
  obtain ⟨_, _, lent, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp run
  exact keep.wrote lent rfl rfl ⟨rfl, rfl, fun _ => rfl⟩

theorem free_if_settled (run : sockets.tcp.TcpSockets.free_if_settled tcp s at_ = ok b) : R s b := by
  obtain ⟨_, mid, _, host, pull, settled, ends⟩ := StackEffect.tcpSockets_free_if_settled_iff.mp run
  have settled : R s { mid with host } := keep.trans (keep.pulled pull) (keep.asked (.settled settled) rfl ⟨rfl, rfl, id⟩)
  rcases ends with ⟨-, rfl⟩ | ⟨-, _, _, lent, rfl⟩
  · exact settled
  · exact keep.trans settled (keep.wrote lent rfl rfl ⟨rfl, rfl, id⟩)

theorem remove (run : sockets.tcp.TcpSockets.remove tcp s at_ = ok b) : R s b := by
  obtain ⟨_, _, _, abort, left, freed⟩ := StackEffect.tcpSockets_remove_iff.mp run
  refine keep.trans ?_ (keep.trans (keep.leave left) (keep.free_if_settled freed))
  exact keep.asked (.aborted abort) rfl ⟨rfl, rfl, id⟩

theorem release (run : sockets.tcp.TcpSockets.release tcp s at_ = ok b) : R s b := by
  rcases StackEffect.tcpSockets_release_iff.mp run with ⟨_, removed⟩ | ⟨_, _, _, name_, called, ends⟩
  · exact keep.remove removed
  · have row := congrArg some (StackEffect.tcpSockets_name_at_row name_)
    rcases ends with ⟨_, _, _, left, back, rfl⟩ | ⟨_, removed⟩
    · refine keep.trans ?_ (keep.trans (keep.leave left) (keep.asked (.gaveBack back) rfl ⟨rfl, rfl, id⟩))
      exact keep.asked (.called (call := .Release _) row called) rfl ⟨rfl, rfl, id⟩
    · refine keep.trans ?_ (keep.remove removed)
      exact keep.asked (.called (call := .Release _) row called) rfl ⟨rfl, rfl, id⟩

theorem abort_before_open (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp s at_ = ok b) : R s b := by
  obtain ⟨aborted, _, abort, rfl⟩ := StackEffect.tcpSockets_abort_before_open_ran run
  cases aborted.getD false
  · exact keep.asked (.aborted abort) rfl ⟨rfl, rfl, id⟩
  · exact keep.asked (.aborted abort) rfl ⟨rfl, rfl, fun _ => rfl⟩

theorem give_changed {who : fictionet_interface_streams.tcp.TcpName} (row : who.row = at_) {old new}
    (run : sockets.tcp.TcpSockets.give_changed tcp s who old new = ok b) : R s b :=
  StackEffect.tcpSockets_give_changed_keep keep.refl keep.trans (fun run => by
    obtain ⟨_, _, called, rfl⟩ := StackEffect.tcpSockets_give_ran run
    exact keep.asked (.called (call := .Set _ _) (congrArg some row) called) rfl ⟨rfl, rfl, fun _ => rfl⟩) run

theorem finish_open {who : fictionet_interface_streams.tcp.TcpName} (row : who.row = at_) {endpoint}
    (run : sockets.tcp.TcpSockets.finish_open tcp s at_ who endpoint = ok b) : R s b := by
  obtain ⟨_, _, _, _, lent, gave⟩ := StackEffect.tcpSockets_finish_open_ran run
  refine keep.trans ?_ (keep.give_changed row gave)
  exact keep.wrote lent rfl rfl ⟨rfl, rfl, fun _ => rfl⟩

/-- An open that is taken names the row. -/
theorem open_passive (laws : TcpStorageLaws Mem) {port bound answer}
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp s at_ port bound = ok (answer, b)) :
    R s b ∧ ∀ who, answer = .Ok who → who.row = at_ := by
  have named {host next : fictionet_layer_tcp.Tcp TM B G C O} {now said}
      (called : fictionet_layer_tcp.Tcp.host_call Mem host now (.OpenPassive at_ port bound) = ok (said, next)) (who)
      (is : StackEffect.openAnswer said = .Ok who) : who.row = at_ := by
    cases said <;> cases is
    exact (TcpTop.open_passive_listens laws called).1
  obtain ⟨said, host, called, ends⟩ := StackEffect.tcpSockets_open_passive_ran run
  have first : R s { s with host } := keep.asked (.called (call := .OpenPassive ..) rfl called) rfl ⟨rfl, rfl, id⟩
  rcases ends with ⟨_, -, refused⟩ | ⟨-, rfl, rfl⟩
  · rcases StackEffect.tcpSockets_open_refused_ran refused with ⟨-, rfl, rfl⟩ | ⟨-, _, _, pull, ends⟩
    · exact ⟨first, nofun⟩
    · have pulled := keep.trans first (keep.pulled pull)
      rcases ends with ⟨-, rfl, rfl⟩ | ⟨-, _, _, called, rfl, rfl⟩
      · exact ⟨pulled, nofun⟩
      · refine ⟨keep.trans pulled ?_, named called⟩
        exact keep.asked (.called (call := .OpenPassive ..) rfl called) rfl ⟨rfl, rfl, id⟩
  · exact ⟨first, named called⟩

end TcpStepsKeep

section

variable {R : sockets.tcp.TcpSockets TM TE B G C O → sockets.tcp.TcpSockets TM TE B G C O → Prop}
  {s b : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle} (refl : R s s)
  (keep : ∀ slot, sockets.tcp.TcpSockets.row_of tcp s handle = ok (.Ok slot) → TcpStepsKeep tcp slot R)
include refl keep

theorem tcpSockets_set_options_keeps {options answer}
    (run : sockets.tcp.TcpSockets.set_options tcp s handle options = ok (answer, b)) : R s b := by
  rcases StackEffect.tcpSockets_set_options_ran run with rfl | ⟨slot, _, _, _, _, _, here, lent, rfl, ends⟩
  · exact refl
  · have keep := keep slot here
    rcases ends with rfl | ⟨_, row, gave⟩
    · exact keep.wrote lent rfl rfl ⟨rfl, rfl, id⟩
    · refine keep.trans ?_ (keep.give_changed row gave)
      exact keep.wrote lent rfl rfl ⟨rfl, rfl, id⟩

theorem tcpSockets_listen_keeps (laws : TcpStorageLaws Mem) {endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp s handle endpoint = ok (answer, b)) : R s b := by
  rcases StackEffect.tcpSockets_listen_ran run with ⟨-, rfl⟩ | ⟨slot, _, _, _, here, -, -, opened, ends⟩
  · exact refl
  · have keep := keep slot here
    obtain ⟨first, named⟩ := keep.open_passive laws opened
    rcases ends with ⟨who, is, finished⟩ | ⟨_, _, _, -, waited, ends⟩
    · exact keep.trans first (keep.finish_open (named who is) finished)
    · obtain ⟨_, -, ⟨-, rfl, rfl⟩ | ⟨-, _, _, aborted, opened, rfl⟩⟩ :=
        StackEffect.tcpSockets_listen_after_time_wait_ran waited
      · rcases ends with ⟨-, rfl⟩ | ⟨_, no, _⟩
        · exact first
        · cases no
      · obtain ⟨second, named⟩ := keep.open_passive laws opened
        have both := keep.trans first (keep.trans (keep.abort_before_open aborted) second)
        rcases ends with ⟨-, rfl⟩ | ⟨who, is, finished⟩
        · exact both
        · refine keep.trans both (keep.finish_open (named who ?_) finished)
          split at is <;> cases is
          rfl

end

end StackGlue.Poll
