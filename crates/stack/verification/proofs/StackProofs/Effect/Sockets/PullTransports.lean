import Library
import FictionetStack.Groups.sockets_upper_SocketSet_pull_tcp
import FictionetStack.Groups.sockets_upper_SocketSet_pull_transports

/-! The pull of the transports' reports, `pull_tcp` and `pull_transports`: the one place proofs read them. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
  {now : U64}

/-- `pull_tcp` takes TCP's reports up, and marks the table reported and touched when there was one. -/
theorem socketSet_pull_tcp_iff :
    sockets.upper.SocketSet.pull_tcp tcp udp ss now = ok after ↔
      ∃ more ts, sockets.tcp.TcpSockets.pull_reports tcp ss.tcp now = ok (more, ts) ∧
        after = { ss with tcp := { ts with touched := ts.touched || more, reported := ts.reported || more } } := by
  unfold sockets.upper.SocketSet.pull_tcp
  constructor
  · intro run
    obtain ⟨⟨more, ts⟩, pulled, run⟩ := Library.bind_ok_inv run
    refine ⟨more, ts, pulled, ?_⟩
    cases more <;> cases Library.ok_inj run <;> simp
  · rintro ⟨more, ts, pulled, rfl⟩
    cases more <;> simp [pulled]

/-- `pull_transports` is `pull_tcp`, and then UDP's pull unless UDP keeps no send error and no socket of it
waits. -/
theorem socketSet_pull_transports_iff :
    sockets.upper.SocketSet.pull_transports tcp udp ss now = ok after ↔
      ∃ mid, sockets.upper.SocketSet.pull_tcp tcp udp ss now = ok mid ∧
        (mid.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp mid.udp = ok false ∧
            after = { mid with udp_quiet := true } ∨
          (mid.udp.udp.send_error ≠ none ∨ sockets.udp.UdpSockets.waiting udp mid.udp = ok true) ∧
            ∃ handed us, sockets.udp.UdpSockets.pull_all udp mid.udp now = ok (handed, us) ∧
              after = { mid with udp := us, arrived_changed := handed || mid.arrived_changed, udp_quiet := false }) := by
  unfold sockets.upper.SocketSet.pull_transports
  constructor
  · intro run
    obtain ⟨mid, first, run⟩ := Library.bind_ok_inv run
    obtain ⟨quiet, asked, run⟩ := Library.bind_ok_inv run
    refine ⟨mid, first, ?_⟩
    cases err : mid.udp.udp.send_error with
    | some _ =>
      obtain rfl : quiet = false := by simpa [err, core.option.Option.is_none] using asked.symm
      obtain ⟨⟨handed, us⟩, pulled, run⟩ := Library.bind_ok_inv run
      exact .inr ⟨.inl nofun, handed, us, pulled, by cases handed <;> exact (Library.ok_inj run).symm⟩
    | none =>
      simp only [err, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at asked
      obtain ⟨waits, read, said⟩ := Library.bind_ok_inv asked
      cases waits with
      | false =>
        obtain rfl : quiet = true := by simpa using said.symm
        exact .inl ⟨rfl, read, (Library.ok_inj run).symm⟩
      | true =>
        obtain rfl : quiet = false := by simpa using said.symm
        obtain ⟨⟨handed, us⟩, pulled, run⟩ := Library.bind_ok_inv run
        exact .inr ⟨.inr read, handed, us, pulled, by cases handed <;> exact (Library.ok_inj run).symm⟩
  · rintro ⟨mid, first, ⟨err, read, rfl⟩ | ⟨owes, handed, us, pulled, rfl⟩⟩
    · simp [first, err, read, core.option.Option.is_none]
    · have asked : (if core.option.Option.is_none mid.udp.udp.send_error = true then do
            let waits ← sockets.udp.UdpSockets.waiting udp mid.udp
            ok (decide ¬waits = true)
          else ok false) = ok false := by
        rcases owes with err | read
        · simp [core.option.Option.is_none, err]
        · split <;> simp [read]
      simp only [first, Std.bind_ok, asked, pulled]
      cases handed <;> simp

#print axioms socketSet_pull_tcp_iff
#print axioms socketSet_pull_transports_iff

end StackEffect
