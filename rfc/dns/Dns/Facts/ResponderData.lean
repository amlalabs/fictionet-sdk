import Dns.Facts.DoNothing
import Dns.Spec.ResponderData

section

namespace Dns.Run
/-- With data that never changes, `ResponderRunOkOver` is `ResponderRunOk`. -/
theorem responderRunOkOver_const (p : Responder) (run : ResponderRun) :
    ResponderRunOkOver p (fun _ => ⟨p.zones, p.held, p.blocked⟩) run ↔ ResponderRunOk p run := by
  have hp : p.withData ⟨p.zones, p.held, p.blocked⟩ = p := by
    cases p; rfl
  unfold ResponderRunOkOver ResponderRunOk
  simp only [hp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, h2⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact h1 i hi
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => h1 _ (List.getElem_mem hi), h2⟩

open Dns.Satisfiable

/-- The world's run, with the world's data at every query, meets
`ResponderRunOkOver`. -/
theorem world_over : ResponderRunOkOver responder (fun _ => ⟨responder.zones, responder.held, responder.blocked⟩)
    responderRun :=
  (responderRunOkOver_const _ _).mpr responderRun_ok

/-- The world's run with every reply withheld fails `ResponderRunOkOver`
(RFC 8906 1 and RFC 6891 7, through `ServedOk`). -/
theorem silent_over :
    ¬ ResponderRunOkOver responder (fun _ => ⟨responder.zones, responder.held, responder.blocked⟩)
      ⟨responderRun.served.map fun s => { s with reply := none }, responderRun.streams⟩ :=
  fun h => Dns.DoNothing.silent_run ((responderRunOkOver_const _ _).mp h)

/-- A run that took up none of the two pipelined queries on its TCP
connection fails `ResponderRunOkOver`, whatever data it served (RFC 7766
6.2.1.1). -/
theorem untaken_over (p : Responder) (data : Nat → ServedData) :
    ¬ ResponderRunOkOver p data ⟨[], [(1, Dns.Satisfiable.stream)]⟩ := by
  intro h
  refine Dns.DoNothing.untaken_pipeline p ⟨fun s hs => ?_, h.2⟩
  simp at hs

end Dns.Run

end
