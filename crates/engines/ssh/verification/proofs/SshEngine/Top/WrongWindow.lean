import SshEngine.Top.Window

/-! # Servers that `Window.Bounded` refuses

A small server for one channel, with three faults to choose from. It runs over a
whole connection: the client opens a channel, sends data, the program reads, and
the server gives the window back. Without a fault it keeps the bound on that
run, and with any one of them it doesn't. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.Window

private inductive Fault where
  | none
  /-- It notes another number for the client's channel than the client gave. -/
  | number
  /-- It opens the channel with a larger window than it notes. -/
  | opening
  /-- It gives the window back before the program has read. -/
  | early
  deriving DecidableEq

/-- What the server notes: the client's number, the octets that wait for the
program and the window it counts. `ins` and `outs` are the packets so far. The
payloads are slices, and what they hold does not matter. -/
private structure Server where
  peer : U32 := 0#u32
  unread : Nat := 0
  left : Nat := 0
  ins : List (types.Msg (Slice U8) Unit) := []
  outs : List (types.Msg (Slice U8) Unit) := []

private inductive Call where
  | open_ (number : U32)
  | data (octets : Slice U8)
  | read
  | adjust

/-- One call on the server, whose channel is number 0 and whose window is 64. The
server that notes a wrong number also tells the client 64 octets too many. -/
private def step (fault : Fault) (s : Server) : Call → Server
  | .open_ number =>
    { s with
      peer := if fault = .number then 8#u32 else number, left := 64
      ins := s.ins ++ [.ChannelOpen number 64#u32 32#u32 .Session]
      outs := s.outs ++ [.ChannelOpenConfirmation number 0#u32
        (if fault = .opening then 65#u32 else 64#u32) 64#u32 (Slice.new U8)] }
  | .data octets =>
    { s with
      unread := s.unread + octets.length, left := s.left - octets.length
      ins := s.ins ++ [.ChannelData 0#u32 octets] }
  | .read => { s with unread := if fault = .early then s.unread else 0 }
  | .adjust =>
    { s with
      left := 64
      outs := s.outs ++ [.ChannelWindowAdjust 7#u32 (if fault = .number then 128#u32 else 64#u32)] }

private def run (fault : Fault) (octets : Slice U8) : Server :=
  [Call.open_ 7#u32, .data octets, .read, .adjust].foldl (step fault) {}

private def Keeps (s : Server) : Prop :=
  Bounded id 64#u32 (fun _ => s.unread) s.ins s.outs

variable {octets : Slice U8}

private theorem open_run (fault : Fault) :
    Open 0#u32 7#u32 (if fault = .opening then 65#u32 else 64#u32)
      (run fault octets).ins (run fault octets).outs := by
  constructor <;> simp [Joined, run, step, openings, opens, ends, List.filter]

variable (size : octets.length = 64)

include size

theorem right_server_keeps : Keeps (run .none octets) := by
  rintro mine theirs window ⟨joined, _, _⟩
  by_cases ours : 0#u32 = mine
  · subst ours
    simp [Joined, run, step, openings, opens, since, ends, List.filter] at joined
    simp [run, step, granted, used, since, ends, size, ← joined]
  · simp [Joined, run, step, openings, opens, ours, List.filter] at joined

/-- What the server notes is within its window at the end, but the client was
told 64 octets too many. -/
theorem wrong_number_is_refused :
    (run .number octets).unread + (run .number octets).left ≤ 64 ∧
    (run .number octets).peer ≠ 7#u32 ∧ ¬ Keeps (run .number octets) := by
  refine ⟨by simp [run, step], by simp [run, step], fun keeps => ?_⟩
  have := keeps _ _ _ (open_run .number)
  simp [run, step, granted, used, since, ends, size] at this

theorem wrong_opening_is_refused : ¬ Keeps (run .opening octets) := by
  intro keeps
  have := keeps _ _ _ (open_run .opening)
  simp [run, step, granted, used, since, ends, size] at this

theorem early_window_is_refused : ¬ Keeps (run .early octets) := by
  intro keeps
  have := keeps _ _ _ (open_run .early)
  simp [run, step, granted, used, since, ends, size] at this

end SshEngine.Window
