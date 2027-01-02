import UdpLayer.Top.Form.LiveSettings
import UdpLayer.Top.Form.Pull

/-! # UDP's form over settings that change

`udpConfiguredForm` is `udpPullForm` with three events more: `.configure` sets the settings the later
events are judged under, `.grow` makes one more socket, with no memory, and `.refit` gives a socket queues of a size, or
takes them away. Without them the form reads `udpPullForm`'s logs
(`udpConfiguredForm_lift_pull`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- Host state for evolving UDP configuration alongside `RunWithResolution`. -/
structure RunWithConfig where
  res : Udp.Host.RunWithResolution
  live : Option UdpLiveCfg := none

/-- The same run with these sockets. -/
def RunWithConfig.withSockets (run : RunWithConfig) (sockets : Udp.Host.Sockets) : RunWithConfig :=
  { run with res := { run.res with udp := { run.res.udp with sockets } } }

/-- Evolving-configuration UDP RFC events: ordinary `UdpPullEvent`s, internal `.configure` and `.grow`,
and `.refit`, which asks for queues of the size `size` at `slot` and is told whether they are there. -/
inductive UdpConfiguredEvent where
  | pull (event : UdpPullEvent)
  | configure (live : UdpLiveCfg)
  | grow
  | refit (slot : Nat) (size : Udp.Host.QueueSize) (done : Bool)

def udpConfiguredInit (facts₀ : Udp.Host.Facts) (q : RunWithConfig) : Prop :=
  facts₀.Coherent ∧ q = { res := { udp := { host := { ports := [] }, sockets := facts₀.sockets } }, live := none }

def UdpConfiguredEvent.step (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (before : RunWithConfig)
    (ev : UdpConfiguredEvent) (after : RunWithConfig) : Prop :=
  match ev with
  | .pull (.base e) =>
      after.live = before.live ∧
      Udp.Host.ResolutionEvent.step (Message := Msg)
        (effectiveConfigFacts facts₀ c₀ before.live) before.res e after.res
  | .pull (.reportPull _) => after = before
  | .configure lv => after = { before with live := some lv }
  | .grow => after = before.withSockets before.res.udp.sockets.grow
  | .refit slot size done => ∃ sockets,
      before.res.udp.sockets.Refits (∃ sent ∈ before.res.udp.sending, sent.slot = slot) slot size done sockets ∧
        after = before.withSockets sockets

/-- Evolving-configuration UDP `Rfc` with unchanged boundary types and `udpPullReading`. -/
def udpConfiguredForm (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    Rfc UdpConfiguredEvent (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) UdpSaid) (Sum Udp.Host.Call UdpAsk) Udp.Host.ToIp :=
  Rfc.ofSteps (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
    (fun q => q.res.pending = [] ∧ q.res.udp.errors = [])
    (fun | .pull e => (udpPullForm facts₀).below e | .configure _ | .grow | .refit .. => [])
    (fun | .pull e => (udpPullForm facts₀).above e | .configure _ | .grow => []
         | .refit slot size _ => [.inr (.refit slot size)])
    (fun | .pull e => (udpPullForm facts₀).up e | .configure _ | .grow => []
         | .refit _ _ done => [.inr (.refitted done)])
    (fun | .pull e => (udpPullForm facts₀).down e | .configure _ | .grow | .refit .. => [])
    (fun _ => none)

/-- Reading the images of a list is reading the list, where each image reads as its source. -/
theorem flatMap_map_of_eq {α β γ : Type} (f : α → List γ) (g : β → List γ) (m : α → β)
    (h : ∀ e, g (m e) = f e) (l : List α) : (l.map m).flatMap g = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, h, ih]

/-- Lossless pre-sync log lift from `udpPullForm facts₀` into `udpConfiguredForm facts₀ c₀`. -/
theorem udpConfiguredForm_lift_pull {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {log : List UdpPullEvent} {history : List UdpPullHistoryItem}
    {qRes : Udp.Host.RunWithResolution}
    (hRun : Rfc.Runs (fun st : Udp.Host.RunWithResolution =>
        facts₀.Coherent ∧ st = { udp := { host := { ports := [] }, sockets := facts₀.sockets } })
      (Udp.Host.ResolutionEvent.step (Message := Msg) facts₀) (udpPullLog log) qRes)
    (hKept : Kept (udpPullForm facts₀) udpPullReading log history) :
    Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
      (log.map UdpConfiguredEvent.pull) { res := qRes, live := none } ∧
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading (log.map UdpConfiguredEvent.pull) history := by
  have liftRun : ∀ (l : List UdpPullEvent) (q : Udp.Host.RunWithResolution),
      Rfc.Runs (fun st : Udp.Host.RunWithResolution =>
          facts₀.Coherent ∧ st = { udp := { host := { ports := [] }, sockets := facts₀.sockets } })
        (Udp.Host.ResolutionEvent.step (Message := Msg) facts₀) (udpPullLog l) q →
      Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
        (l.map UdpConfiguredEvent.pull) { res := q, live := none } := by
    intro l; induction l using List.reverseRecOn with
    | nil =>
      intro q hr; generalize hxs : udpPullLog [] = xs at hr
      cases hr with
      | nil hinit => exact .nil ⟨hinit.1, by rw [hinit.2]⟩
      | snoc _ _ => simp [udpPullLog] at hxs
    | append_singleton l e ih =>
      intro q hr; rw [udpPullLog_append] at hr
      cases e with
      | reportPull empty =>
        rw [show udpPullLog [.reportPull empty] = [] from rfl, List.append_nil] at hr
        rw [List.map_append, List.map_singleton]; exact .snoc (ih q hr) rfl
      | base ev =>
        rw [show udpPullLog [.base ev] = [ev] from rfl] at hr
        generalize hxs : udpPullLog l ++ [ev] = xs at hr
        cases hr with
        | nil _ => simp at hxs
        | snoc hprev hstep =>
          have hlEq := List.append_inj_left' hxs rfl
          have hevEq := List.singleton_inj.mp (List.append_inj_right' hxs rfl)
          subst hlEq; subst hevEq
          rw [List.map_append, List.map_singleton]; exact .snoc (ih _ hprev) ⟨rfl, hstep⟩
  have lifted := liftRun log qRes hRun
  refine ⟨lifted, ⟨_, lifted⟩, ?_, ?_, ?_, ?_⟩
  · rw [flatMap_map_of_eq (udpPullForm facts₀).below _ UdpConfiguredEvent.pull (fun _ => rfl)]; exact hKept.below
  · rw [flatMap_map_of_eq (udpPullForm facts₀).above _ UdpConfiguredEvent.pull (fun _ => rfl)]; exact hKept.above
  · change List.Forall₂ udpPullReading.up (ups history) ((log.map UdpConfiguredEvent.pull).flatMap _)
    rw [flatMap_map_of_eq (udpPullForm facts₀).up _ UdpConfiguredEvent.pull (fun _ => rfl)]; exact hKept.up
  · change List.Forall₂ udpPullReading.down (downs history) ((log.map UdpConfiguredEvent.pull).flatMap _)
    rw [flatMap_map_of_eq (udpPullForm facts₀).down _ UdpConfiguredEvent.pull (fun _ => rfl)]; exact hKept.down

/-- Appending `.configure lv` updates `q.live` on unchanged boundary history `h`. -/
theorem udpConfiguredForm_configure_step {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig} (lv : UdpLiveCfg)
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q)
    (hKept : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h) :
    Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l ++ [.configure lv]) { q with live := some lv } ∧
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ [.configure lv]) h := by
  have run' := Rfc.Runs.snoc hRun (show UdpConfiguredEvent.step facts₀ c₀ q (.configure lv) _ from rfl)
  refine ⟨run', ⟨_, run'⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_singleton, show (udpConfiguredForm facts₀ c₀).below (.configure lv) = [] from rfl, List.append_nil]; exact hKept.below
  · rw [List.flatMap_append, List.flatMap_singleton, show (udpConfiguredForm facts₀ c₀).above (.configure lv) = [] from rfl, List.append_nil]; exact hKept.above
  · change List.Forall₂ udpPullReading.up (ups h) ((l ++ [UdpConfiguredEvent.configure lv]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton, show (udpConfiguredForm facts₀ c₀).up (.configure lv) = [] from rfl, List.append_nil]; exact hKept.up
  · change List.Forall₂ udpPullReading.down (downs h) ((l ++ [UdpConfiguredEvent.configure lv]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton, show (udpConfiguredForm facts₀ c₀).down (.configure lv) = [] from rfl, List.append_nil]; exact hKept.down

end UdpLayerTop
