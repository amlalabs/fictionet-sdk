import DhcpEngine.Effect.Server.Top.Tick
import DhcpEngine.Step.Server.Restore
import DhcpEngine.Step.Server.Total.Tick
import DhcpEngine.Top.Server.SampleRun

/-! # Concrete witnesses for the server's acceptance test

`s0` is the server that `Builder::build_in` makes of `sample` at one second. `witness` is the run
of one `step` of it a millisecond later, which reports that the clock moved.

The mutant `mutStep` is a `step` that forgets every binding. `refutes_forget`: the RFC statement
fails for it, since RFC 2131 keeps an active binding across a tick (`Dhcp.ServerTickStep`) and the
one `step` of a run from `s0` drops the client's live lease. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerCheck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The server that `build_in` makes of `sample` at one second. -/
noncomputable def s0 : Server := made.choose

theorem build_ok : server.builder.Builder.build_in mem sample ⟨1000000#u64⟩ arenas = ok (.Ok s0) :=
  made.choose_spec

/-- What `s0` holds: the binding of `sample`, and no offer. -/
structure Holds (s : Server) : Prop where
  now : s.state.now_ms = 1000#u64
  bindings_len : s.state.bindings_len = 1#usize
  bindings : s.state.bindings.val = [row0]
  offers_len : s.state.offers_len = 0#usize
  offers : s.state.offers = arenas.offers

theorem holds : Holds s0 := by
  obtain ⟨ms, read, config, l, heads, built⟩ := DhcpServerBuild.build_in_ok (laws_of lawful) build_ok
  obtain ⟨now_s, rows, declined, restored⟩ := built.restored
  obtain ⟨⟨places, same⟩, -⟩ := DhcpServerRestore.built_state (laws_of lawful).toLaws built restored
  have one : sample.settings.bindings.val = [row0] := Slice.from_val _ _
  have length := restored.bindings_length
  have kept := restored.bindings_rows
  change rows.val.length = rows0.val.length at length
  change rows.val.take sample.settings.bindings.val.length = _ at kept
  rw [show rows0.val.length = sample.settings.bindings.val.length from rfl] at length
  rw [← length, List.take_length, one] at kept
  exact {
    now := by rw [same]; exact UScalar.eq_of_val_eq (read.trans (by simp))
    bindings_len := by rw [same]; exact UScalar.eq_of_val_eq (by simp [one])
    bindings := by rw [same]; exact kept
    offers_len := by rw [same]
    offers := by rw [same] }

/-- A `step` a millisecond later returns, and reports that the clock moved. -/
theorem step_ok : ∃ s1, server.Server.step mem s0 ⟨1001000#u64⟩ = ok (true, s1) := by
  have laws := laws_of lawful
  obtain ⟨_, _, config, l, heads, built⟩ := DhcpServerBuild.build_in_ok laws build_ok
  obtain ⟨ms, read, value⟩ := Machines.as_millis_spec ⟨1001000#u64⟩
  obtain ⟨⟨moved, s1⟩, run⟩ := DhcpServerTotalTick.tick_total mem laws.toLaws config s0.state
    (DhcpServerRestore.built_inv laws.toLaws built).1 ms
  obtain rfl : moved = true := by
    cases DhcpEffect.Server.tick_to_run mem s0.state config ms moved s1 run with
    | late before =>
      have before := (UScalar.lt_equiv _ _).1 before
      rw [holds.now] at before
      simp at before value
      omega
    | moves => rfl
  refine ⟨{ s0 with state := s1 }, ?_⟩
  rw [server.Server.step, built.view, bind_ok, read, bind_ok, run, bind_ok]
  rfl

/-! ## The mutant: a `step` that forgets every binding -/

def mutStep (_inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.Server M B O D Pl J Po Va Pa Cl Cs Su) (_time : fictionet_core.Time) :
    Result (Bool × server.Server M B O D Pl J Po Va Pa Cl Cs Su) :=
  ok (true, { s with state := { s.state with bindings_len := 0#usize } })

/-- RFC 2131 keeps an active binding across a tick: a server whose `step` forgets bindings breaks
the statement on the one-step run from `s0`. -/
theorem refutes_forget : ¬ (srvRunsRfc @mutStep) := by
  intro h
  obtain ⟨-, -, -, ticks⟩ := h mem lawful sample ⟨1000000#u64⟩ arenas s0 build_ok 1
    (fun i => if i = 0 then s0 else { s0 with state := { s0.state with bindings_len := 0#usize } })
    (fun _ => true) (fun _ => ⟨0#u64⟩) (fun _ => true) (fun _ => Slice.new U8)
    (fun _ => DhcpAddress.unspecified) (fun _ => Slice.new U8) (fun _ => .Silent)
    (fun _ => Slice.new U8) rfl (by intro i hi; obtain rfl : i = 0 := (by omega); rfl)
  have step := ticks _ (List.mem_filterMap.2 ⟨0, by simp, rfl⟩)
  have keep := step.1 (srvScoped sample.settings.pools.val row0.pool row0.key) (srvBinding row0)
  have live : row0.state = .Live := rfl
  have expiry : row0.expires_s = none := rfl
  simp [Dhcp.ServerDb.active, mem, holds.bindings, holds.bindings_len, Dhcp.ltT, live,
    expiry] at keep

/-! ## The witness -/

theorem witness :
    ∃ (A M B O D Pl J Po Va Pa Cl Cs Su : Type)
      (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (_ : srvLawful inst)
      (b : server.builder.Builder A) (now : fictionet_core.Time)
      (arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su)
      (s0 : server.Server M B O D Pl J Po Va Pa Cl Cs Su)
      (_ : server.builder.Builder.build_in inst b now arenas = ok (.Ok s0))
      (n : Nat) (st : Nat → server.Server M B O D Pl J Po Va Pa Cl Cs Su) (ticks : Nat → Bool)
      (time : Nat → fictionet_core.Time) (done : Nat → Bool) (payload : Nat → Slice U8)
      (iface : Nat → core.net.ip_addr.Ipv4Addr) (out : Nat → Slice U8)
      (outcome : Nat → server.Outcome) (out' : Nat → Slice U8) (_ : st 0 = s0)
      (_ : ∀ i < n, if ticks i then server.Server.step inst (st i) (time i) = ok (done i, st (i + 1))
        else server.Server.receive inst (st i) (payload i) (iface i) (out i) =
          ok (outcome i, st (i + 1), out' i)), True :=
  ⟨Unit, _, _, _, _, _, _, _, _, _, _, _, _, mem, lawful, sample, ⟨1000000#u64⟩, arenas, s0, build_ok, 1,
    fun i => if i = 0 then s0 else step_ok.choose, fun _ => true, fun _ => ⟨1001000#u64⟩, fun _ => true,
    fun _ => Slice.new U8, fun _ => DhcpAddress.unspecified, fun _ => Slice.new U8,
    fun _ => .Silent, fun _ => Slice.new U8, rfl,
    fun i hi => by obtain rfl : i = 0 := (by omega); exact step_ok.choose_spec, trivial⟩

end DhcpServerCheck
