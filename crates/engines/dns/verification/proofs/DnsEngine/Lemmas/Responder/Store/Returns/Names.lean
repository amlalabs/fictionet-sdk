import DnsEngine.Lemmas.Names.Anywhere

/-! # Comparing names returns, whatever octets are there

The store compares the name it was given with the names of its rows. The comparisons return from any place in
octets that leave Rust room to count on past them (`Roomy`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

/-- A place in these octets, and one label past it, can be counted. -/
def Roomy (octets : Slice U8) : Prop := octets.length + 256 ≤ Usize.max

@[step]
theorem same_name_returns (x : Slice U8) (a : Usize) (y : Slice U8) (b : Usize) :
    zones.same_name x a y b ⦃ fun _ => True ⦄ := by
  obtain ⟨_, run⟩ := DnsEngineNames.same_name_returns x y a b
  simp [run]

@[step]
theorem labels_returns (x : Slice U8) (a : Usize) (room : Roomy x) : zones.labels x a ⦃ fun _ => True ⦄ := by
  obtain ⟨_, run⟩ := DnsEngineNames.labels_returns x room a
  simp [run]

@[step]
theorem below_returns (x : Slice U8) (a : Usize) (y : Slice U8) (b : Usize) (roomX : Roomy x) (roomY : Roomy y) :
    zones.below x a y b ⦃ fun _ => True ⦄ := by
  obtain ⟨_, labels⟩ := DnsEngineNames.labels_returns y roomY b
  obtain ⟨_, run⟩ := DnsEngineNames.below_returns roomX a labels
  simp [run]

@[step]
theorem strictly_below_returns (x : Slice U8) (a : Usize) (y : Slice U8) (b : Usize) (roomX : Roomy x) (roomY : Roomy y) :
    responder.names.strictly_below x a y b ⦃ fun _ => True ⦄ := by
  unfold responder.names.strictly_below
  step*

end DnsStoreReturns
