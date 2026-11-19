import DnsEngineRust.HeldRun
import DnsEngineRust.Wake

/-! # `wake` on the held-question run

From `Dns.new` with `Witness.config`, the started engine has no wake, and
with the question of `HeldRun` held its wake is now (time 0): the spec's
`wake` of `{}` and of `heldState`, through `wake_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Satisfiable (creditConfig)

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

end DnsEngineRust.Witness

#print axioms DnsEngineRust.Witness.wake_start
#print axioms DnsEngineRust.Witness.wake_held
