import CoreProofs.Lemmas.Copies
import DhcpEngine.Effect.Server.Top.Clone
import DhcpEngine.Inv.Server.Copy
import DhcpEngine.Top.Server.Build
import DhcpEngine.Top.Server.Clock
import DhcpEngine.Top.Server.Runs
import DhcpEngine.Top.Server.Top
import DhcpEngine.Top.Server.Total

/-! # The server that runs keeps the time that the program gives

Every call keeps the invariant and moves the clock as `clockAfter` says (`DhcpServerTop.server_call_contract`), and a copy has the rows and the
clock of the original. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEngineRfc DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerView
open DhcpServerEffect (ok_inj)

set_option autoImplicit false

namespace DhcpServerClock

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type} {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
  {clones : Clones B O D Pl J Po Va Pa Cl Cs Su}
  {copy : server.Server M B O D Pl J Po Va Pa Cl Cs Su → Result (server.Server M B O D Pl J Po Va Pa Cl Cs Su)}
  {s s' : server.Server M B O D Pl J Po Va Pa Cl Cs Su} {time : fictionet_core.Time}

/-- What is true after any calls. -/
structure Holds (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (s : server.Server M B O D Pl J Po Va Pa Cl Cs Su) (time : fictionet_core.Time)
    (config : server.config.Config) : Prop where
  view : server.Kept.view inst s.kept = ok config
  inv : Inv inst config s.state
  clock : s.state.now_ms.val = time.micros.val / 1000

theorem Holds.next {config : server.config.Config} (holds : Holds inst s time config) (laws : Laws inst) {call : Call} {answer : Returned}
    {after : fictionet_core.Time}
    (step : Called inst s.state config call answer s'.state ∧ s'.kept = s.kept)
    (moved : clockAfter s.state call answer = after.micros.val / 1000) : Holds inst s' after config := by
  obtain ⟨inv, ⟨-, clock⟩, -⟩ := DhcpServerTop.server_call_contract inst laws config _ _ _ _ holds.inv step.1
  exact ⟨step.2 ▸ holds.view, inv, clock.trans moved⟩

theorem Holds.copied {config : server.config.Config} (holds : Holds inst s time config) (faithful : clones.Faithful inst)
    (run : clones.server inst s = ok s') : Holds inst s' time config := by
  have tables := DhcpEffect.Server.clone_to_run run
  have same {X T : Type} {read : core.convert.AsRef X (Slice T)} {clone : core.clone.Clone X} (law : CopyReads read clone) {x y : X}
      (run : clone.clone x = ok y) : viewOf read y = viewOf read x := by rw [viewOf, law x y run, viewOf]
  refine ⟨?_, ?_, ?_⟩
  · rw [← holds.view, server.Kept.view, server.Kept.view, faithful.pools _ _ tables.pools, faithful.values _ _ tables.values,
      faithful.parameters _ _ tables.parameters, faithful.clients _ _ tables.clients, faithful.classes _ _ tables.classes,
      faithful.subnets _ _ tables.subnets, tables.rules]
  · rw [tables.state]
    exact holds.inv.of_views (same faithful.bindings tables.bindings) (same faithful.offers tables.offers)
      (same faithful.declined tables.declined) (same faithful.places tables.places) (same faithful.joined tables.joined)
  · rw [tables.state]
    exact holds.clock

/-- A copy keeps what is true of the original. -/
def KeepsHolds (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (copy : server.Server M B O D Pl J Po Va Pa Cl Cs Su → Result (server.Server M B O D Pl J Po Va Pa Cl Cs Su)) : Prop :=
  ∀ {s s' time config}, Holds inst s time config → copy s = ok s' → Holds inst s' time config

theorem reached_holds (lawful : srvLawful inst) (copies : KeepsHolds inst copy)
    (reached : Reached inst (server.Server.step inst) (server.Server.receive inst) copy s time) :
    ∃ config, Holds inst s time config := by
  have laws := laws_of lawful
  induction reached with
  | built made =>
    obtain ⟨_, read, config, l, heads, built⟩ := DhcpServerBuild.build_in_ok laws made
    obtain ⟨_, _, _, restored⟩ := built.restored
    obtain ⟨⟨_, same⟩, -⟩ := DhcpServerRestore.built_state laws.toLaws built restored
    exact ⟨config, built.view, (DhcpServerRestore.built_inv laws.toLaws built).1, by rw [same]; exact read⟩
  | stepped _ run before =>
    obtain ⟨config, holds⟩ := before
    exact ⟨config, holds.next laws.toLaws (step_state holds.view run) rfl⟩
  | refused _ run before =>
    obtain ⟨config, holds⟩ := before
    exact ⟨config, holds.next laws.toLaws (step_state holds.view run) holds.clock⟩
  | received _ run before =>
    obtain ⟨config, holds⟩ := before
    exact ⟨config, holds.next laws.toLaws (receive_state holds.view run) holds.clock⟩
  | copied _ run before => exact before.imp fun _ holds => copies holds run

private theorem keeps_time (lawful : srvLawful inst) (copies : KeepsHolds inst copy) :
    KeepsTime inst (server.Server.step inst) (server.Server.receive inst) copy where
  clock reached := (reached_holds lawful copies reached).choose_spec.clock
  answers reached run := by
    obtain ⟨config, holds⟩ := reached_holds lawful copies reached
    obtain ⟨⟨ms, read, run⟩, -⟩ := step_state holds.view run
    rw [← holds.clock, ← as_millis_val read]
    exact (DhcpEffect.Server.tick_to_run _ _ _ _ _ _ run).moved_iff
  unchanged {s _ _ s'} reached run := by
    obtain ⟨config, holds⟩ := reached_holds lawful copies reached
    obtain ⟨⟨_, _, called⟩, kept⟩ := step_state holds.view run
    cases s
    cases s'
    exact congrArg₂ _ kept (DhcpServerTick.tick_false _ _ _ _ _ called)

/-- On all lawful memory whose copies have the rows of the original, the clock of the server that runs is the time that the program gave. -/
theorem server_keeps_time (lawful : srvLawful inst) (faithful : clones.Faithful inst) :
    KeepsTime inst (server.Server.step inst) (server.Server.receive inst) (clones.server inst) :=
  keeps_time lawful fun holds => holds.copied faithful

/-- So it is on memory from an allocator, for a program that makes no copy. -/
theorem allocated_keeps_time (A : Type) :
    KeepsTime (owned A) (server.Server.step (owned A)) (server.Server.receive (owned A)) noCopy :=
  keeps_time (owned_lawful A) fun _ run => by simp [noCopy] at run

/-- Every `step` returns, also one of a copy. -/
theorem step_returns (lawful : srvLawful inst) (faithful : clones.Faithful inst)
    (reached : Reached inst (server.Server.step inst) (server.Server.receive inst) (clones.server inst) s time)
    (now : fictionet_core.Time) : ∃ answer, server.Server.step inst s now = ok answer := by
  obtain ⟨config, holds⟩ := reached_holds lawful (fun holds => holds.copied faithful) reached
  obtain ⟨ms, read, -⟩ := Machines.as_millis_spec now
  obtain ⟨_, run⟩ := (DhcpServerTotal.call_total inst (laws_of lawful).toLaws config _ holds.inv).1 ms
  rw [server.Server.step, holds.view, bind_ok, read, bind_ok, run, bind_ok]
  exact ⟨_, rfl⟩

/-- `Builder::build` starts a run too, on the memory that it takes from the allocator. -/
theorem allocated_reached {A : Type} {clone : core.clone.Clone A} {b : server.builder.Builder A} {now : fictionet_core.Time} {s step receive copy}
    (made : server.builder.Builder.build clone b now = ok (.Ok s)) : Reached (owned A) step receive copy s now :=
  .built (server_build_starts made).choose_spec

/-- The `Clone` of each array of `arrays`. -/
def arrayClones (bindings offers declined places joined pools values parameters clients classes subnets : Usize) :
    Clones (Std.Array server.Binding bindings)
    (Std.Array server.Offer offers)
    (Std.Array server.Declined declined)
    (Std.Array server.places.Place places)
    (Std.Array U8 joined)
    (Std.Array server.config.PoolRow pools)
    (Std.Array U8 values)
    (Std.Array server.config.ParamRow parameters)
    (Std.Array server.config.ClientParamRow clients)
    (Std.Array server.config.ClassParamRow classes)
    (Std.Array server.config.SubnetParamRow subnets) where
  bindings := core.clone.CloneArray _ server.Binding.Insts.CoreCloneClone
  offers := core.clone.CloneArray _ server.Offer.Insts.CoreCloneClone
  declined := core.clone.CloneArray _ server.Declined.Insts.CoreCloneClone
  places := core.clone.CloneArray _ server.places.Place.Insts.CoreCloneClone
  joined := core.clone.CloneArray _ core.clone.CloneU8
  pools := core.clone.CloneArray _ server.config.PoolRow.Insts.CoreCloneClone
  values := core.clone.CloneArray _ core.clone.CloneU8
  parameters := core.clone.CloneArray _ server.config.ParamRow.Insts.CoreCloneClone
  clients := core.clone.CloneArray _ server.config.ClientParamRow.Insts.CoreCloneClone
  classes := core.clone.CloneArray _ server.config.ClassParamRow.Insts.CoreCloneClone
  subnets := core.clone.CloneArray _ server.config.SubnetParamRow.Insts.CoreCloneClone

/-- A copy of an array has the rows of the original. -/
theorem arrays_faithful (bindings offers declined places joined pools values parameters clients classes subnets : Usize) :
    (arrayClones bindings offers declined places joined pools values parameters clients classes subnets).Faithful
      (arrays bindings offers declined places joined pools values parameters clients classes subnets) := by
  constructor <;> exact fun x y run => congrArg _ (ok_inj ((Machines.Storage.copies_array (fun _ => rfl) _ x).symm.trans run)).symm

end DhcpServerClock
