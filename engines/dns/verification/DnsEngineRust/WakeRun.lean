import DnsEngineRust.HeldRun
import DnsEngineRust.TickRuns
import DnsEngineRust.Wake

/-! # `wake` on runs from `Dns.new`

Each witness takes a state a run from `Dns.new` with `Witness.config`
reaches, and reads its wake through `wake_spec` (the spec's `wake`):

* `wake_start`: the started engine has no wake.
* `wake_held`: with the question of `HeldRun` held, the wake is now
  (time 0).
* `wake_opening`: `tcp_run` after the drain of its `Connect`. The lookup
  is TCP-first with an open to its next server pending, so its time is
  the open's timeout (10000 ms), below its deadline (30000 ms) and after
  its `next` (0), which does not count (`lookupTime`).
* `wake_idle`: `idle_run` at 4999 ms, with one server connection that has
  nothing outstanding. Its time is its last activity (0) plus the
  configured server idle timeout (5000 ms), after the clock (`closeTime`).

A client connection with nothing outstanding gives no such witness: the
spec never sets `negotiatedIdle`, so its idle timeout is 0 and the tick
that leaves it idle also closes it (`closeIdle`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Satisfiable (creditConfig source upstream)

namespace DnsEngineRust.Witness

theorem wake_start : ∃ (st0 st0' : WEngine) (w : Option U64),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    wake.Dns.wake st0 = ok (w, st0') ∧ w = none ∧ Rel creditConfig st0' {} := by
  obtain ⟨st0, hnew, h0⟩ := run_start
  obtain ⟨w, st0', run, h', hw⟩ := wake_spec h0
  have hspec : DnsEngine.wake creditConfig {} = none := rfl
  rw [hspec] at hw
  cases w with
  | none => exact ⟨st0, st0', none, hnew, run, rfl, h'⟩
  | some _ => cases hw

theorem wake_held : ∃ (st0 st1 st1' : WEngine) (m : message.Message (Slice U8) message.RECORDS)
    (w : Option U64),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    server.Dns.serve_query sliceOctets st0 (.Udp serverEp peerEp) m 24#usize = ok st1 ∧
    wake.Dns.wake st1 = ok (w, st1') ∧ w.map (·.val) = some 0 ∧
    Rel creditConfig st1' heldState := by
  obtain ⟨st0, st1, m, hnew, -, hserve, h1⟩ := held_start
  obtain ⟨w, st1', run, h', hw⟩ := wake_spec h1
  have hspec : DnsEngine.wake creditConfig heldState = some 0 := rfl
  rw [hspec] at hw
  exact ⟨st0, st1, st1', m, w, hnew, hserve, run, hw, h'⟩

theorem wake_opening : ∃ (st0 st1 st2 st3 st3' : WEngine) (l r : Endpoint) (w : Option U64),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Lookup tcpRequest) = ok (none, st1) ∧
    Dns.step sliceOctets st1 (.Tick 0#u64) = ok (none, st2) ∧
    Dns.step sliceOctets st2 .Drain = ok (some (.Connect l r), st3) ∧
    wake.Dns.wake st3 = ok (w, st3') ∧ w.map (·.val) = some 10000 ∧
    tcpOpened.opening = [(source, upstream, 10000)] ∧ tcpOpened.lookups = [tcpOpenPending] ∧
    tcpOpenPending.next < 10000 ∧ 10000 < tcpOpenPending.request.deadline ∧
    Rel creditConfig st3' { tcpOpened with output := [] } := by
  obtain ⟨st0, st1, st2, st3, -, -, -, -, l, r, -, -, -, -, hnew, run1, -, run2, -, run3, -, -, h3,
    -⟩ := tcp_run
  obtain ⟨w, st3', run, h', hw⟩ := wake_spec h3
  have hspec : DnsEngine.wake creditConfig { tcpOpened with output := [] } = some 10000 := by
    decide
  rw [hspec] at hw
  exact ⟨st0, st1, st2, st3, st3', l, r, w, hnew, run1, run2, run3, run, hw, by decide, rfl,
    by decide, by decide, h'⟩

theorem wake_idle : ∃ (st0 st1 st2 st2' : WEngine) (w : Option U64),
    Dns.new (Slice U8) 2#usize 1#usize 128#usize 257#usize 257#usize config = ok (some st0) ∧
    Dns.step sliceOctets st0 (.Established serverConn) = ok (none, st1) ∧
    Dns.step sliceOctets st1 (.Tick 4999#u64) = ok (none, st2) ∧
    wake.Dns.wake st2 = ok (w, st2') ∧ w.map (·.val) = some 5000 ∧
    serverConnView.activity + creditConfig.serverIdle = 5000 ∧ (connAt 4999).now = 4999 ∧
    Rel creditConfig st2' (connAt 4999) := by
  obtain ⟨st0, st1, st2, -, -, -, hnew, run1, -, run2, h2, -⟩ := idle_run
  obtain ⟨w, st2', run, h', hw⟩ := wake_spec h2
  have hspec : DnsEngine.wake creditConfig (connAt 4999) = some 5000 := by decide
  rw [hspec] at hw
  exact ⟨st0, st1, st2, st2', w, hnew, run1, run2, run, hw, rfl, rfl, h'⟩

end DnsEngineRust.Witness

#print axioms DnsEngineRust.Witness.wake_start
#print axioms DnsEngineRust.Witness.wake_held
#print axioms DnsEngineRust.Witness.wake_opening
#print axioms DnsEngineRust.Witness.wake_idle
