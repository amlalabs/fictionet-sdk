import DnsEngineRust.Witness
import DnsJoint

/-! # A run from `Dns::new` that answers a malformed query with FORMERR

The engine is the one of `Witness` (`config`, which agrees with
`creditConfig`: the listener `192.0.2.53:53` is one of the host's unicast
addresses). The octets are `DnsJoint.duplicateOptBytes`: a query header
with QR clear, three questions and two OPT records, which the codec
rejects (RFC 6891 section 6.1.1) and which must get FORMERR
(`duplicate_opt_mustReply`).

* `badOctets_view`: the Rust input's failure view, read from the octets, is
  `duplicateOptFailure`, the failure the spec's host delivers for them
  (`duplicate_opt_delivered`).
* `malformed_run`: `Malformed` on the UDP route from `192.0.2.7:50000` to
  the listener, then `Drain`. Each step is `step_refines`. The spec has
  exactly one transition for the first input (the route listens and is
  connected, the header is whole with QR clear, the OPT finding is true,
  and `ServerRoute` forces the reply route to the listener's own address),
  so the engine's state after it is related to the spec state holding the
  one FORMERR output; the drain returns `Output::Respond` on that route
  whose view is that output. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Satisfiable (creditConfig listener peer serverRoute drain_inv duplicateOptBytes
  duplicateOptFailure duplicate_opt_below duplicate_opt_delivered model_obligations)

set_option linter.unusedSimpArgs false

namespace DnsEngineRust.Witness

theorem duplicateOpt_length : duplicateOptBytes.length ≤ 65535 := by decide +kernel

/-- The octets of the malformed query, as the slice the engine holds. -/
noncomputable def badOctets : Slice U8 := sliceOf duplicateOptBytes duplicateOpt_length

theorem badOctets_bytes : bytesOf (ob := sliceOctets) badOctets = duplicateOptBytes := by
  rw [bytesOf_eq (s := badOctets) rfl]
  exact octetsView_sliceOf _ _

set_option maxRecDepth 4096 in
/-- What the codec recovers from `duplicateOptBytes`. -/
theorem duplicateOpt_recovers :
    DnsEngine.Interface.Recovers duplicateOptBytes duplicateOptFailure := by
  have hd := model_obligations.deliver serverRoute duplicateOptBytes
  rw [duplicate_opt_delivered] at hd
  exact hd.2.2

/-- The failure the Rust input stands for is `duplicateOptFailure`. -/
theorem badOctets_view : failView (ob := sliceOctets) badOctets true = duplicateOptFailure := by
  obtain ⟨hhead, hq, -, -, hopt⟩ := duplicateOpt_recovers
  simp only [failView, badOctets_bytes]
  rw [← hhead, ← hq, ← hopt]
  rfl

theorem duplicateOpt_header :
    Dns.decodeHeader (bytesOf (ob := sliceOctets) badOctets) =
      Dns.decodeHeader duplicateOptBytes := by
  rw [badOctets_bytes]

/-- The FORMERR the spec queues for the malformed query. -/
noncomputable def formErrOut : DnsEngine.Output :=
  DnsEngine.malformedOutput creditConfig serverRoute duplicateOptFailure
    (Dns.decodeHeader duplicateOptBytes)

/-- `ServerRoute` from the listener: its address is a unicast address of
the host, so the reply goes from the listener itself to the peer. -/
theorem serverRoute_forced {reply : DnsEngine.Route}
    (h : DnsEngine.ServerRoute creditConfig serverRoute reply) : reply = serverRoute := by
  cases reply with
  | tcp k => exact absurd h (by simp [DnsEngine.ServerRoute, serverRoute])
  | udp src dst =>
    simp only [DnsEngine.ServerRoute, serverRoute] at h
    obtain ⟨hdst, -, hsrc⟩ := h
    have hu : listener.addr ∈ creditConfig.unicastAddresses := by decide
    rcases hsrc with ⟨hs, -⟩ | ⟨hn, -⟩
    · subst hs; subst hdst; rfl
    · exact absurd hu hn

theorem malformed_below :
    DnsEngine.Interface.InputBelow creditConfig {}
      (.malformed serverRoute duplicateOptFailure) := by
  refine ⟨⟨by decide, by decide, Or.inl (by decide)⟩, by decide, duplicate_opt_below⟩

/-- The spec has one transition for the malformed query at the start:
FORMERR on the listener's route. The route listens and is connected, the
header is whole with QR clear (so not `malformedIgnored`), the codec found
OPT (so not `malformedClassicIgnored`), and `ServerRoute` fixes the reply
route. -/
theorem malformed_inv {o : Option DnsEngine.Output} {s : DnsEngine.State}
    (t : DnsEngine.Transition creditConfig {} (.malformed serverRoute duplicateOptFailure) o s) :
    o = none ∧ s = { output := [formErrOut] } := by
  cases t with
  | malformed _ reply _ hh hl hc hhead hqr hsr =>
    have hreply := serverRoute_forced hsr
    subst hreply
    have hhh : hh = Dns.decodeHeader duplicateOptBytes := by
      simp only [duplicateOptFailure, Option.some.injEq] at hhead
      exact hhead.symm
    subst hhh
    exact ⟨rfl, rfl⟩
  | malformedIgnored _ _ hn =>
    exfalso
    rcases hn with hn | hn | hn | ⟨hh, hhead, hqr⟩
    · exact absurd hn (by decide)
    · exact absurd hn (by decide)
    · exact absurd hn (by simp [duplicateOptFailure])
    · simp only [duplicateOptFailure, Option.some.injEq] at hhead
      subst hhead
      exact absurd hqr (by decide +kernel)
  | malformedClassicIgnored _ _ hn => exact absurd hn (by simp [duplicateOptFailure])

/-- The run: `Malformed` with the octets of `duplicateOptBytes` on the
listener's UDP route, then `Drain`, from `Dns::new`. The first step
returns nothing and leaves the engine related to the spec state holding
exactly the FORMERR output; the drain returns `Output::Respond` on the
listener's route, whose view is that output, and leaves the engine
related to the empty state. -/
theorem malformed_run : ∃ (st0 st1 st2 : WEngine) (r : Route) (o : Origin (Slice U8)),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    failView (ob := sliceOctets) badOctets true = duplicateOptFailure ∧
    Dns.step sliceOctets st0 (.Malformed (.Udp serverEp peerEp) badOctets true) = ok (none, st1) ∧
    Rel creditConfig st1 { output := [DnsEngine.malformedOutput creditConfig
      (routeView (.Udp serverEp peerEp)) (failView (ob := sliceOctets) badOctets true)
      (Dns.decodeHeader (bytesOf (ob := sliceOctets) badOctets))] } ∧
    Dns.step sliceOctets st1 .Drain = ok (some (.Respond r o), st2) ∧
    routeView r = routeView (.Udp serverEp peerEp) ∧
    emitView creditConfig (.Respond r o) = DnsEngine.malformedOutput creditConfig
      (routeView (.Udp serverEp peerEp)) (failView (ob := sliceOctets) badOctets true)
      (Dns.decodeHeader (bytesOf (ob := sliceOctets) badOctets)) ∧
    Rel creditConfig st2 {} := by
  have hroute : routeView (.Udp serverEp peerEp) = serverRoute := by
    simp only [routeView, serverEp_view, peerEp_view]; rfl
  have hout : DnsEngine.malformedOutput creditConfig (routeView (.Udp serverEp peerEp))
      (failView (ob := sliceOctets) badOctets true)
      (Dns.decodeHeader (bytesOf (ob := sliceOctets) badOctets)) = formErrOut := by
    rw [hroute, badOctets_view, duplicateOpt_header]; rfl
  rw [hout]
  obtain ⟨st0, hnew, h0⟩ := run_start
  have hin1 : inputView (.Malformed (.Udp serverEp peerEp) badOctets true : Input (Slice U8) 1#usize) =
      .malformed serverRoute duplicateOptFailure := by
    simp only [inputView, hroute, badOctets_view]
  obtain ⟨o1, st1, s1, run1, t1, h1, r1⟩ :=
    step_refines h0 DnsEngine.Interface.Reachable.start
      (.Malformed (.Udp serverEp peerEp) badOctets true) (by rw [hin1]; exact malformed_below)
      trivial ⟨badOctets, rfl⟩
  rw [hin1] at t1
  obtain ⟨ho1, hs1⟩ := malformed_inv t1
  subst hs1
  have ho1 := output_none ho1
  subst ho1
  -- Drain: the FORMERR comes out.
  obtain ⟨o2, st2, s2, run2, t2, h2, -⟩ := step_refines h1 r1 .Drain trivial trivial
  obtain ⟨ho2, hs2⟩ := drain_inv (x := formErrOut) (rest := []) rfl t2
  have hs2' : s2 = {} := by rw [hs2]
  subst hs2'
  cases o2 with
  | none => simp at ho2
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ho2
    cases x with
    | Respond rr oo =>
      have hr : routeView rr = routeView (.Udp serverEp peerEp) := by
        cases oo with
        | Malformed b opt =>
          simp only [emitView, respondView, formErrOut, DnsEngine.malformedOutput,
            DnsEngine.Output.respond.injEq] at ho2
          rw [hroute]; exact ho2.1
        | Query b rc =>
          simp [emitView, respondView, formErrOut, DnsEngine.malformedOutput,
            DnsEngine.serverOutput] at ho2
      exact ⟨st0, st1, st2, rr, oo, hnew, badOctets_view, run1, h1, run2, hr, ho2, h2⟩
    | Query r id q opt => simp [emitView, formErrOut, DnsEngine.malformedOutput] at ho2
    | Connect l r => simp [emitView, formErrOut, DnsEngine.malformedOutput] at ho2
    | Close k => simp [emitView, formErrOut, DnsEngine.malformedOutput] at ho2
    | Failed h w => simp [emitView, formErrOut, DnsEngine.malformedOutput] at ho2

end DnsEngineRust.Witness

#print axioms DnsEngineRust.Witness.badOctets_view
#print axioms DnsEngineRust.Witness.malformed_run
