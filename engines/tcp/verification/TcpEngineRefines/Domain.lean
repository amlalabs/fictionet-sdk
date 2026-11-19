import TcpEngineRefines.StartWitness

/-! # The machine's domain is not empty (decision 1)

Owner decision 1: the machine's limits are an explicit hypothesis on the
run, and the engine fails closed past them. These two facts show the
limits leave a usable machine:

- `default_sized`: `Config::default()` at the sizes the Rust tests use is a
  configuration the engine's storage holds (`Sized`) and the spec allows
  (`ValidConfig` of the machine's start), in the world of any ISS source
  and pair.
- `horizon_years`: the clock limit `horizon` (the Rust `control::HORIZON`)
  is 146,235,603 years of milliseconds. A full 64-bit clock would give
  about 584 million years; the engine stops two bits and four sequence
  cycles earlier.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- `Config::default()` at the Rust test sizes fits the engine's storage and
is a configuration the spec allows. -/
theorem default_sized (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    Sized defaultConfig testSizes ∧
      TcpSpec.ValidConfig
        (startOf (plainWorld src pair) 64#usize 64#usize 160#usize defaultConfig).engine.tcb :=
  ⟨(default_accepts src pair).2.2.2, (default_accepts src pair).1⟩

/-- The clock limit in years of 365 days. -/
theorem horizon_years : TcpSpec.horizon / (1000 * 60 * 60 * 24 * 365) = 146235603 := by
  decide

#print axioms default_sized
#print axioms horizon_years

end TcpEngineRefines
