import NetProofs.Lemmas.Calls.ListenFill
import NetProofs.Lemmas.Calls.ListenGivesUp
import NetProofs.Top.Calls.Listen
import StackProofs.Top.Accept.TcpFits

/-! # What `listen` did, on a network a program reached

One of its four ways out (`OpenRun`), told of the sockets it took. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p} {named : ListenEnd} {backlog : Usize} {buffers : TcpBuffers}
  {options : TcpOptions}

inductive Listened (n : NetOf p) (named : ListenEnd) (backlog : Usize) (buffers : TcpBuffers) (options : TcpOptions) :
    SocketAnswer TcpListener ListenError → NetOf p → Prop where
  | invalid (no : NoListener backlog buffers options) : Listened n named backlog buffers options (.Err .InvalidOption) n
  | port (can : ¬ NoListener backlog buffers options) (zero : named.port = 0#u16) :
      Listened n named backlog buffers options (.Err .Unaddressable) n
  | opened {dev : p.D} {hs : List sockets.TcpHandle} {listening : sockets.listener.Listening} {ss : p.Sockets}
      (can : ¬ NoListener backlog buffers options) (port : named.port ≠ 0#u16)
      (filled : Filled n dev ⟨none, none, 0#usize, backlog, named, buffers, options⟩ hs ss listening) (all : hs.length = backlog.val) :
      Listened n named backlog buffers options (.Ok { listening }) (withSockets n ss)
  | full {dev : p.D} {ss : p.Sockets} (can : ¬ NoListener backlog buffers options) (port : named.port ≠ 0#u16)
      (gone : ListenSockets n dev ⟨none, none, 0#usize, backlog, named, buffers, options⟩ True [] ss)
      (why : ¬ TcpRoom n buffers backlog.val ∨ NoNames (withSockets n ss)) :
      Listened n named backlog buffers options (.Err .Full) (withSockets n ss)

private theorem listener_can (some_ : backlog ≠ 0#usize) (fits : sockets.layout.tcp_fits buffers = ok true)
    (hop : options.hop_limit ≠ some 0#u8) : ¬ NoListener backlog buffers options := by
  obtain ⟨_, again, is⟩ := tcp_fits_spec buffers
  cases Library.ok_inj (fits.symm.trans again)
  rintro (zero | misfit | none_)
  · exact some_ zero
  · exact is.mp rfl misfit
  · exact hop none_

/-- The names that lack are told by how many were given. -/
private theorem NoNames.still (none_ : NoNames n) (number : left.sockets.tcp.host.generation = n.sockets.tcp.host.generation) :
    NoNames left := by
  obtain ⟨said, now, is⟩ := TcpTop.names_left_spec p.tcp.fictionet_layer_tcpmemoryMemoryInst left.sockets.tcp.host
  obtain ⟨_, again, was⟩ := TcpTop.names_left_spec p.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host
  cases Library.ok_inj (none_.symm.trans again)
  rw [number, ← was] at is
  exact now.trans (congrArg ok (Bool.eq_false_iff.mpr fun yes => nomatch is.mp yes))

theorem listened {T : Type} {into : core.convert.Into T ListenEnd} {at_ : T} {answer} (reached : Reached n)
    (ran : nativeOpens.listen p into n at_ backlog buffers options = ok (answer, left)) :
    ∃ named, into.into at_ = ok named ∧ Listened n named backlog buffers options answer left := by
  rw [listen_eq] at ran
  obtain ⟨named, converted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨given, ss⟩, run, rest⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
  refine ⟨named, converted, ?_⟩
  obtain ⟨dev, _, start⟩ := reached.between
  have none_ : Filled n dev ⟨none, none, 0#usize, backlog, named, buffers, options⟩ [] n.sockets
      ⟨none, none, 0#usize, backlog, named, buffers, options⟩ :=
    { ListenSockets.start start with is := rfl, held := rfl, within := Nat.zero_le _, picked := fun _ => nofun }
  cases listen_run run with
  | invalid bad =>
    refine .invalid (bad.imp_right (Or.imp_left fun no => ?_))
    obtain ⟨_, again, is⟩ := tcp_fits_spec buffers
    cases Library.ok_inj (no.symm.trans again)
    exact by_contra fun fits => nomatch is.mpr fits
  | port some_ fits hop zero => exact .port (listener_can some_ fits hop) zero
  | opened some_ fits hop port fill whole =>
    obtain ⟨hs, filled, -⟩ := none_.run start port hop fill
    exact .opened (listener_can some_ fits hop) port filled
      (filled.within.antisymm (filled.held ▸ not_lt.mp whole))
  | full some_ fits hop port fill short back =>
    obtain ⟨hs, filled, why⟩ := none_.run start port hop fill
    have is := filled.is
    obtain ⟨gone, number⟩ := filled.giving.give_up filled.held (by rw [is] at back; exact back)
    refine .full (listener_can some_ fits hop) port gone ((why (by rw [is]; exact short)).symm.imp ?_ ?_)
    · rintro all ⟨rows, nodup, length, suits⟩
      have most := (nodup.subperm fun r mem => all r (suits r mem)).length_le
      have less : _ < backlog.val := short
      rw [List.length_map, ← filled.held] at most
      omega
    · exact (·.still number)

end NetAccept
