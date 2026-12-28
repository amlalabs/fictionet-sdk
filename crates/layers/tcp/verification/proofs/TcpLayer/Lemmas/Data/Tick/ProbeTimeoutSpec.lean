import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Output.ProbeStep
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # A timeout of the probes' timer always answers

`probe_timeout_ok`: on a row that probes, `Conn::probe_timeout` answers. `probing_tail_ok`: so does the tail of the
tick whose persist timer ran out there. `timeout_ended_closed`: what a timeout
that ends a row out of SYN-RECEIVED leaves. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerRetransmitTimeout

set_option autoImplicit false

namespace TcpLayerTopDataTick

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {c out : conn.Conn B E} {now : U64}

/-- A timeout that ends a row out of SYN-RECEIVED closes it; its rings and rows keep their storage. -/
theorem timeout_ended_closed (lwB : PoolProofs.Lawful bR bM) (notReceived : c.incarnation.state ≠ .SynReceived)
    (tx : RingWf lwB c.send_buffer) (rx : RingWf lwB c.recv_buffer)
    (run : TimeoutCountedRun bR bM eR eM c now true out) :
    out.incarnation.state = .Closed ∧ RingWf lwB out.send_buffer ∧ RingWf lwB out.recv_buffer ∧
      out.send_buffer.storage = c.send_buffer.storage ∧ out.recv_buffer.storage = c.recv_buffer.storage ∧
      out.early.rows = c.early.rows ∧ out.sacked.rows = c.sacked.rows ∧
      out.incarnation.rtt_config = c.incarnation.rtt_config ∧ out.incarnation.rtt = c.incarnation.rtt ∧
      out.generation = c.generation ∧ out.incarnation.ends = c.incarnation.ends ∧ out.now = c.now := by
  cases run with
  | listen _ _ received => exact absurd received notReceived
  | close _ _ _ _ sendClear earlyClear sackedClear closeRow =>
    obtain ⟨_, cleared, -, -, -, wf, -⟩ := ring_clear_spec lwB c.send_buffer tx
    rw [TcpEffect.ring_clear_eq] at cleared sendClear
    rw [TcpEffect.runs_clear_eq] at earlyClear sackedClear
    obtain rfl := Library.ok_inj cleared
    obtain rfl := Library.ok_inj sendClear
    obtain rfl := Library.ok_inj earlyClear
    obtain rfl := Library.ok_inj sackedClear
    rw [TcpEffect.close_row_eq] at closeRow
    obtain rfl := Library.ok_inj closeRow
    exact ⟨rfl, wf, rx, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (bR bM eR eM) in
theorem probe_timeout_ok (probes : TcpEffect.probing c = true) (now : U64) :
    ∃ ended out, output.Conn.probe_timeout bR bM eR eM c now = ok (ended, out) := by
  have answers : ∀ ended counted, TcpEffect.ProbeCounted bR bM eR eM c now ended counted →
      ∃ ended out, output.Conn.probe_timeout bR bM eR eM c now = ok (ended, out) := fun ended counted count =>
    ⟨ended, _, (TcpEffect.probe_timeout_effect bR bM eR eM probes now ended _).mpr ⟨counted, count, rfl⟩⟩
  cases handoff : c.incarnation.retrans.first_handoff with
  | Deferred => exact answers _ _ (.put_off handoff)
  | None =>
  obtain ⟨el, elapsed, -⟩ := TcpLayerTier1.sub0_eq now (since c)
  have back := TcpLayerReturnsToListen.returns_to_listen_eq bR bM eR eM (advised c)
  cases r2 : r2Due c el with
  | false => exact answers _ _ (.counts handoff (.goOn elapsed r2))
  | true =>
    by_cases goes : (TcpLayerStateRead.synReceived c.incarnation.state &&
        TcpLayerReturnsToListen.returnsToListen (advised c)) = true
    · simp only [Bool.and_eq_true] at goes
      obtain ⟨received, backs⟩ := goes
      have listen := (TcpLayerPassiveBackToListen.passive_back_to_listen_effect bR bM eR eM
        (advised c) _).mpr (.mk (TcpEffect.listen_again_eq bR bM eR eM (advised c)))
      exact answers _ _ (.counts handoff (.listen elapsed r2 (TcpLayerStateRead.synReceived_of received)
        (back.trans (congrArg ok backs)) listen))
    · exact answers _ _ (.counts handoff (.close elapsed r2 back (Bool.eq_false_iff.mpr goes)
        (TcpEffect.ring_clear_eq _ _ _) (TcpEffect.runs_clear_eq _ _ _) (TcpEffect.runs_clear_eq _ _ _)
        (TcpEffect.close_row_eq bR bM eR eM _)))

variable (bR bM eR eM) in
/-- The tail of a tick answers on a row that probes, once its persist timer has run out. -/
theorem probing_tail_ok (probes : TcpEffect.probing c = true)
    (due : seq.reached c.incarnation.timers.persist now = ok true) :
    ∃ out, TcpEffect.ProbingTail bR bM eR eM c now out := by
  cases probe : TcpEffect.probeDue c now with
  | false => exact ⟨_, .early (TcpEffect.unprobed_of_early probes due probe) probe⟩
  | true =>
    obtain ⟨ended, out, timeout⟩ := probe_timeout_ok bR bM eR eM probes now
    cases ended with
    | true => exact ⟨out, .ended probe timeout⟩
    | false => exact ⟨_, .owed probe timeout⟩

end TcpLayerTopDataTick
