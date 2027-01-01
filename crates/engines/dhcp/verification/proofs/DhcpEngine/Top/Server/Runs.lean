import DhcpEngine.Lemmas.Server.Setup.Spec
import DhcpEngine.Step.Server.Restore

/-! # A run from the builder, as a run of the state on the configuration kept

The top statements speak of `Server::step` and `Server::receive` from `Builder::build_in`. Each
reads the configuration out of what the server keeps, which no call changes (`Kept::view`), and
calls the method of the same name on the state. So a run of the server is one of its state on one
configuration (`runs_of`), with the trace that the statements read (`Runs.trace_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect (bind_ok_iff ok_inj)
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerSetup DhcpServerBuild

set_option autoImplicit false

namespace DhcpEngineRfc

variable {A M B O D Pl J Po Va Pa Cl Cs Su : Type}
variable {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} {s : server.setup.Settings}
variable {config : server.config.Config} {n : Nat}
variable {st : Nat → server.Server M B O D Pl J Po Va Pa Cl Cs Su} {ticks : Nat → Bool}
variable {time : Nat → fictionet_core.Time} {done : Nat → Bool} {payload : Nat → Slice U8}
variable {iface : Nat → core.net.ip_addr.Ipv4Addr} {out out' : Nat → Slice U8}
variable {outcome : Nat → server.Outcome}

/-- Call `i` of a run. -/
abbrev callOf (ticks : Nat → Bool) (time : Nat → fictionet_core.Time) (payload : Nat → Slice U8)
    (iface : Nat → core.net.ip_addr.Ipv4Addr) (out : Nat → Slice U8) (i : Nat) : Call :=
  if ticks i then .step (time i) else .recv (payload i) (iface i) (out i)

/-- What call `i` of a run returned. -/
abbrev returnOf (ticks done : Nat → Bool) (outcome : Nat → server.Outcome)
    (out' : Nat → Slice U8) (i : Nat) : Returned :=
  if ticks i then .ticked (done i) else .received (outcome i) (out' i)

/-- A run from the builder: the state meets the invariant and holds no offer, and every call is
one on `config`, which has the lists and the rules of the settings `s`. -/
structure Runs (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (s : server.setup.Settings)
    (config : server.config.Config) (n : Nat)
    (st : Nat → server.Server M B O D Pl J Po Va Pa Cl Cs Su) (call : Nat → Call)
    (ans : Nat → Returned) : Prop where
  laws : Laws inst
  rows : KeptRows s config
  rules : RulesOf s config.rules
  start : Inv inst config (st 0).state
  fresh : offersOf inst (st 0).state = []
  view : server.Kept.view inst (st n).kept = ok config
  calls : ∀ i < n, Called inst (st i).state config (call i) (ans i) (st (i + 1)).state

/-- A `step` of the server is one of its state, and leaves what the server keeps as it was. -/
theorem step_state {x x' : server.Server M B O D Pl J Po Va Pa Cl Cs Su} {time : fictionet_core.Time}
    {d : Bool}
    (view : server.Kept.view inst x.kept = ok config)
    (run : server.Server.step inst x time = ok (d, x')) :
    Called inst x.state config (.step time) (.ticked d) x'.state ∧ x'.kept = x.kept := by
  rw [server.Server.step, view, bind_ok] at run
  obtain ⟨ms, read, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨d', s'⟩, ran, same⟩ := bind_ok_iff.1 run
  obtain ⟨rfl, rfl⟩ : d' = _ ∧ _ = x' := by simpa using same
  exact ⟨⟨ms, read, ran⟩, rfl⟩

/-- So is a `receive`. -/
theorem receive_state {x x' : server.Server M B O D Pl J Po Va Pa Cl Cs Su}
    {payload out out' : Slice U8} {iface : core.net.ip_addr.Ipv4Addr} {o : server.Outcome}
    (view : server.Kept.view inst x.kept = ok config)
    (run : server.Server.receive inst x payload iface out = ok (o, x', out')) :
    Called inst x.state config (.recv payload iface out) (.received o out') x'.state ∧
      x'.kept = x.kept := by
  rw [server.Server.receive, view, bind_ok] at run
  obtain ⟨⟨o1, s', out1⟩, ran, same⟩ := bind_ok_iff.1 run
  obtain ⟨rfl, rfl, rfl⟩ : o1 = _ ∧ _ = x' ∧ out1 = _ := by simpa using same
  exact ⟨ran, rfl⟩

private theorem call_state {x x' : server.Server M B O D Pl J Po Va Pa Cl Cs Su} {i : Nat}
    (view : server.Kept.view inst x.kept = ok config)
    (call : if ticks i then server.Server.step inst x (time i) = ok (done i, x')
      else server.Server.receive inst x (payload i) (iface i) (out i) =
        ok (outcome i, x', out' i)) :
    Called inst x.state config (callOf ticks time payload iface out i)
      (returnOf ticks done outcome out' i) x'.state ∧ x'.kept = x.kept := by
  unfold callOf returnOf
  cases kind : ticks i <;> simp only [kind, Bool.false_eq_true, ↓reduceIte] at call ⊢
  · exact receive_state view call
  · exact step_state view call

theorem runs_of (lawful : srvLawful inst) {b : server.builder.Builder A} {now : fictionet_core.Time}
    {arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su} {s0 :
      server.Server M B O D Pl J Po Va Pa Cl Cs Su}
    (run : server.builder.Builder.build_in inst b now arenas = ok (.Ok s0)) (start : st 0 = s0)
    (calls : ∀ i < n, if ticks i then server.Server.step inst (st i) (time i) = ok (done i,
      st (i + 1))
      else server.Server.receive inst (st i) (payload i) (iface i) (out i) =
        ok (outcome i, st (i + 1), out' i)) :
    ∃ config, Runs inst b.settings config n st (callOf ticks time payload iface out)
      (returnOf ticks done outcome out') := by
  have laws := laws_of lawful
  obtain ⟨_, _, config, l, heads, built⟩ := build_in_ok laws run
  obtain ⟨inv, fresh⟩ := DhcpServerRestore.built_inv laws.toLaws built
  have view : ∀ i ≤ n, server.Kept.view inst (st i).kept = ok config := by
    intro i
    induction i with
    | zero => exact fun _ => start ▸ built.view
    | succ i ih => exact fun le => (call_state (ih (by omega)) (calls i le)).2 ▸ ih (by omega)
  exact ⟨config, {
    laws := laws.toLaws
    rows := built.rows
    rules := built.rules
    start := start ▸ inv
    fresh := start ▸ fresh
    view := view n (Nat.le_refl n)
    calls := fun i lt => (call_state (view i (by omega)) (calls i lt)).1 }⟩

/-- The trace that the statements read. -/
theorem Runs.trace_eq (runs : Runs inst s config n st (callOf ticks time payload iface out)
      (returnOf ticks done outcome out')) :
    traceOf inst config (fun i => (st i).state) (callOf ticks time payload iface out)
        (returnOf ticks done outcome out') n =
      srvTrace s inst n st ticks done payload iface outcome out' := by
  unfold traceOf callOf returnOf
  congr 1
  funext i
  cases ticks i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases outcome i <;> simp only [stepOf, dbOf_eq runs.rows] <;> rfl
  · cases done i <;> simp only [stepOf, dbOf_eq runs.rows] <;> rfl

/-- The reasons for a refusal, as the statements read them. -/
theorem refusal_eq (rows : KeptRows s config) (rules : RulesOf s config.rules)
    (x : server.Server M B O D Pl J Po Va Pa Cl Cs Su) (payload out : Slice U8) :
    Refusal inst config x.state payload out = srvRefusal inst s x payload out := by
  simp only [Refusal, MsgRefusal, selfOf_eq rows, outside_eq rows, dbOf_eq rows,
    DhcpServerSetup.poolCount_kept rows, rules.client_id_bytes]
  rfl

end DhcpEngineRfc
