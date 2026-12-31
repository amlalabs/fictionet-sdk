import UdpLayer.Inv.Carries
import UdpLayer.Top.Form.Refit
import UdpLayer.Top.Join.ReportPullForm

/-! # The ledger of a run with `Udp::refit` and new sockets in it

From a log of `udpConfiguredForm` that keeps the settings of the host, UDP's own steps carry on with it
(`Ledger.refits`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {facts : Facts} {c : Cfg}

/-- An event of `rfc/udp` as one of `udpConfiguredForm`. -/
abbrev ownEvent (event : ResolutionEvent Msg) : UdpConfiguredEvent := .pull (.base event)

/-- What was told to UDP's user, of what was told to anyone. -/
def refitProject (told : Told Ab (Sum An Bool) Nr) : Option (Told Ab An Nr) := projectUdpTold (refitTold told)

/-- What crossed in a run with calls of `Udp::refit`. -/
abbrev RefitHistory (M P : Type) :=
  List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf (RefitCall M P) (Sum An Bool) Nr)

theorem udpRefitReading_reads : ReadsAs (udpRefitReading mem) Sum.inl Sum.inl refitProject where
  below := rfl
  above past asked := by
    cases asked with
    | unit rq _ | request rq => cases rq
    | call | refusal =>
      simp only [udpRefitReading, askedAs, udpPullReading, List.filterMap_map]
      rfl
  up {said _} read := by cases said <;> exact read
  down := rfl
  released := rfl
  deferred := rfl
  failed := rfl
  waiting := rfl
  projects said := by cases said <;> rfl

theorem udpConfiguredForm_has : HasEvents (udpConfiguredForm facts c) ownEvent :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- UDP's own steps in a run whose settings are those of the start. -/
theorem runs_own {q q' : RunWithResolution} {es : List (ResolutionEvent Msg)}
    (runs : Rfc.Runs (· = q) (ResolutionEvent.step facts) es q') :
    Rfc.Runs (· = { res := q }) (UdpConfiguredEvent.step facts c) (es.map ownEvent) { res := q' } := by
  induction runs with
  | nil same => exact .nil (same ▸ rfl)
  | snoc _ step before => rw [List.map_append]; exact .snoc before ⟨rfl, step⟩

variable (mem facts c) in
/-- The ledger that carries on from `log` and `whole`, of which `history` is UDP's part. -/
def Ledger.refits {log : List UdpConfiguredEvent} {history : UdpHistory} {whole : RefitHistory M P}
    (projects : Projects refitProject history whole) : Ledger facts where
  Holds l h q := ∃ xs, h = history ++ xs ∧
    Rfc.Runs (udpConfiguredInit facts) (UdpConfiguredEvent.step facts c) (log ++ l.map ownEvent) { res := q } ∧
    Kept (udpConfiguredForm facts c) (udpRefitReading mem) (log ++ l.map ownEvent)
      (whole ++ xs.map (crossedAs Sum.inl Sum.inl))
  extend := by
    rintro l _ q es q' xs' ⟨xs, rfl, run, kept⟩ steps below above up down
    have run' := runs_append run (runs_own (c := c) steps)
    have reads := udpRefitReading_reads (mem := mem)
    refine ⟨xs ++ xs', List.append_assoc .., ?_, ?_⟩ <;> simp only [List.map_append, ← List.append_assoc]
    · exact run'
    · exact kept_append_crossed reads udpConfiguredForm_has (projects.append reads xs) kept ⟨_, run'⟩ below above up down

end UdpLayerTop
