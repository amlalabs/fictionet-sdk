import SshEngine.Effect.Open
import SshEngine.Window.Tie

/-! # The account of a new server -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {read : B → Slice U8}

/-- Before the first packet, there is no channel. -/
def start (size : U32) : Account where
  size
  chans _ := none
  asks _ := none
  said := []
  opened := []
  heard := []
  taken := []
  confirms := []
  opens := []

theorem start_sound (size : U32) : (start size).Sound := by
  have none (n k) : later n k [] = [] := by cases k <;> rfl
  constructor <;> simp [start, Account.told, times, ended, Joins, allowed, total, recent, none]

theorem steady_new {setup now} (run : builder.Builder.build buf w a setup now = ok (.Ok s)) :
    Steady read [] [] [] s := by
  obtain ⟨_, run⟩ := StrictRun.made run
  rw [engine.Server.new] at run
  iterate 3 rw [lift, bind_ok] at run
  obtain ⟨_, output, run⟩ := bind_ok_inv run
  obtain ⟨_, ready, run⟩ := bind_ok_inv run
  obtain ⟨_, held, run⟩ := bind_ok_inv run
  obtain ⟨_, transport, run⟩ := bind_ok_inv run
  obtain ⟨_, inbox, run⟩ := bind_ok_inv run
  iterate 2 obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, channels, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, openings, run⟩ := bind_ok_inv run
  iterate 2 obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, spare, run⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp run
  have output := Queue.new _ output
  have ready := Queue.new _ ready
  have held := Queue.new _ held
  have transport := Queue.new _ transport
  have inbox := Queue.new _ inbox
  have spare := Queue.new _ spare
  have channels := Table.new _ channels
  have openings := Table.new _ openings
  refine ⟨[], start setup.settings.window_bytes, start_sound _, ?_⟩
  constructor <;> simp_all [start, given]

end SshEngine.Window
