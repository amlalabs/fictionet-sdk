import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import RfcFormIpHostDraws4

/-! # The log decides what was drawn

The datagrams a run drew an IPv4 Identification for (`Draws4.drawn`) are read off its log
(`drawn_of_runs`): two runs of one log drew the same, in the same order. -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- The IPv4 datagrams an event draws an Identification for: the one it sends, or the messages it makes
owed. -/
def Ev.draws4 (ch : Choices) : Ev → List Ipv4Datagram
  | .send4 _ _ _ (.sent _ (d :: _)) _ _ => [d]
  | e => e.owes.filterMap (owedDatagram4 ch)

theorem draws4_out_drawn (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4) :
    (a.out added).drawn = a.drawn := by
  unfold Draws4.out
  split <;> rfl

theorem owe_drawn (ch : Choices) :
    ∀ (fs : List StackBoundary.Frame) (a : Draws4),
      (a.owe ch fs).drawn = a.drawn ++ fs.filterMap (owedDatagram4 ch)
  | [], a => by simp [Draws4.owe]
  | f :: fs, a => by
      have step : (a.owe ch (f :: fs)) = (a.oweOne ch f).owe ch fs := rfl
      rw [step, owe_drawn ch fs]
      unfold Draws4.oweOne
      cases h : owedDatagram4 ch f <;> simp [h]

theorem draws4_next_drawn {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} (a : Draws4)
    (s : HostStepAnyIds4 H ch q e q') : (a.next H ch q e q').drawn = a.drawn ++ e.draws4 ch := by
  cases e with
  | send4 now clockMs req r frames u =>
      obtain ⟨q₁, step, rfl⟩ := s
      simp only [HostStep, Step] at step
      obtain ⟨-, paths, -, -, -, -, rfl⟩ := step
      cases r with
      | sent hop wire => cases wire <;> simp [Draws4.next, Draws4.send, Ev.draws4, Ev.owes]
      | refused | localError => simp [Draws4.next, Draws4.send, Ev.draws4, Ev.owes]
  | out now f => simp [Draws4.next, draws4_out_drawn, Ev.draws4, Ev.owes]
  | outUnsent f why => simp [Draws4.next, Ev.draws4, Ev.owes]
  | outTooBig now f => simp [Draws4.next, Ev.draws4, Ev.owes]
  | linkUnreachable nh silent => simp [Draws4.next, Ev.draws4, Ev.owes]
  | linkMtu l => simp only [Draws4.next]; split <;> simp [Ev.draws4, Ev.owes]
  | linkAddress r => simp only [Draws4.next]; split <;> simp [Ev.draws4, Ev.owes]
  | setGateway4 g learned => simp [Draws4.next, Ev.draws4, Ev.owes]
  | _ => exact owe_drawn ch _ a

/-- What a run of `log` drew is what its events draw, in order, for steps that keep the record `Draws4.next`
reads. -/
theorem drawn_of_steps {H : Hosts} {ch : Choices} {P : State × Draws4 → Prop}
    {step : State × Draws4 → Ev → State × Draws4 → Prop} (start : ∀ p, P p → p.2 = {})
    (next : ∀ p e p', step p e p' → HostStepAnyIds4 H ch p.1 e p'.1 ∧ p'.2 = p.2.next H ch p.1 e p'.1)
    {log : List Ev} {p : State × Draws4} (r : Rfc.Runs P step log p) :
    p.2.drawn = log.flatMap (Ev.draws4 ch) := by
  induction r with
  | nil first => rw [start _ first]; rfl
  | @snoc log p p' e _ s ih =>
      obtain ⟨host, record⟩ := next p e p' s
      rw [record, draws4_next_drawn p.2 host, ih]
      simp

/-- What a run of `log` drew, whatever rule `keeps` it met. -/
theorem drawn_of_runs {keeps : State → Draws4 → Prop} {H : Hosts} {ch : Choices} {log : List Ev}
    {p : State × Draws4} (r : Rfc.Runs (StartDraws4 H) (StepDraws4 keeps H ch) log p) :
    p.2.drawn = log.flatMap (Ev.draws4 ch) :=
  drawn_of_steps (fun _ s => s.2.2) (fun _ _ _ s => ⟨s.1, s.2.1⟩) r

end FictionetSpec.Ip.Host.Whole
