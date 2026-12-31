import NetProofs.Lemmas.Calls.ListenRun
import NetProofs.Lemmas.Calls.NoTcp

/-! # What `listen` answers on a network a program reached

The clauses `listens`, `listenRefuses` and `listenLeaves` of `OpensMeet`, each with the clause's own text, for the call
that runs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n left : NetOf p} {at_ : T} {backlog : Usize}
  {buffers : TcpBuffers} {options : TcpOptions} {named : ListenEnd}

/-- "Passive open": each connection that can come is in LISTEN when the call answers. -/
theorem listen_listens {listener : TcpListener} (reached : Reached n) (converted : into.into at_ = ok named)
    (ran : nativeOpens.listen p into n at_ backlog buffers options = ok (.Ok listener, left)) :
    named.port ≠ 0#u16 ∧ ¬ NoListener backlog buffers options ∧ listener.listening.backlog = backlog ∧
      listener.listening.local = named ∧ listener.listening.buffers = buffers ∧ listener.listening.options = options ∧
      ∃ hs, SocketsOf left listener hs ∧ hs.length = backlog.val ∧ TcpPicked n buffers (hs.map (·.row.val)) ∧
        ∀ h ∈ hs, NoTcp n h ∧ TcpIs left h (fun s => s.state = .Listen ∧ s.listen = named) ∧
          TcpHas left h.row.val buffers ∧ TcpReads left h options := by
  obtain ⟨_, _, start⟩ := reached.between
  obtain ⟨_, again, did⟩ := listened reached ran
  cases Library.ok_inj (converted.symm.trans again)
  cases did with
  | opened can port filled all =>
    have is := filled.is
    refine ⟨port, can, by rw [is], by rw [is], by rw [is], by rw [is], _, filled.sockets, all, filled.picked, fun h mem => ?_⟩
    have listens := filled.listens h mem
    exact ⟨no_tcp start.table.ready.entries listens.tag (filled.free mem), listens.status, listens.has, listens.reads⟩

theorem listen_refuses {e : ListenError} (reached : Reached n) (converted : into.into at_ = ok named)
    (ran : nativeOpens.listen p into n at_ backlog buffers options = ok (.Err e, left)) :
    match (generalizing := false) e with
    | .InvalidOption => NoListener backlog buffers options
    | .Unaddressable => ¬ NoListener backlog buffers options ∧ named.port = 0#u16
    | .Full => ¬ NoListener backlog buffers options ∧ named.port ≠ 0#u16 := by
  obtain ⟨_, again, did⟩ := listened reached ran
  cases Library.ok_inj (converted.symm.trans again)
  cases did with
  | invalid no => exact no
  | port can zero => exact ⟨can, zero⟩
  | full can port => exact ⟨can, port⟩

/-- A refused `listen` leaves the network as it was but for the rows it tried. -/
theorem listen_leaves {e : ListenError} (reached : Reached n)
    (ran : nativeOpens.listen p into n at_ backlog buffers options = ok (.Err e, left)) : RowsTried n left := by
  obtain ⟨_, -, did⟩ := listened reached ran
  cases did with
  | invalid | port => exact (Passed.refl _ _).rowsTried
  | full _ _ gone => exact gone.passed.rowsTried

end NetAccept
