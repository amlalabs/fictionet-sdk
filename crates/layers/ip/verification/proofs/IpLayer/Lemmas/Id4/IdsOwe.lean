import IpLayer.Lemmas.Id4.HostIds

/-! # Events and messages owed that draw no Identification

An event may first move the clock on (`IdsOwe.after`), and one that owes nothing, or only messages that are no IPv4
datagrams, keeps the counters (`IdsOwe.undrawn`). An event that owes no message and lets none leave keeps them too
(`IdsStep.still`, `IdsStep.kept`). -/

open Aeneas.Std fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerId4

variable {c c₀ : Config} {owed owe : List StackBoundary.Frame} {i₀ i i' : Whole.Ids4}

/-- The clock moved on before the messages became owed. -/
theorem IdsOwe.after (owes : IdsOwe c owed i owe i') (idle : i₀.Idle i) : IdsOwe c owed i₀ owe i' :=
  ⟨idle.now.trans owes.1, owes.2.1.trans idle.left, by
    simpa only [Whole.Ids4.Owes, idle.counters, idle.left] using owes.2.2⟩

/-- Two hosts with the same secret pick the same counters. -/
theorem IdsOwe.of_key (same : c.ipv4_id_key = c₀.ipv4_id_key) (owes : IdsOwe c owed i owe i') : IdsOwe c₀ owed i owe i' := by
  unfold IdsOwe counterOf at *; rwa [same] at owes

/-- Messages that are no IPv4 datagrams draw nothing. -/
theorem IdsOwe.undrawn (idle : i.Idle i') (none_ : ∀ f ∈ owe, Whole.owedDatagram4 ipChoices f = none) :
    IdsOwe c owed i owe i' :=
  ⟨idle.now, idle.left, .inl ⟨idle.counters, fun f m d is => by rw [none_ f m] at is; cases is⟩⟩

variable {q q' : Whole.State} {e : Whole.Ev}

/-- Two hosts with the same secret pick the same counters. -/
theorem IdsStep.of_key (same : c.ipv4_id_key = c₀.ipv4_id_key) (ids : IdsStep c q i e q' i') : IdsStep c₀ q i e q' i' := by
  unfold IdsStep counterOf at *; rwa [same] at ids

/-- An event that owes no message and lets none leave keeps the counters. -/
theorem IdsStep.still (silent : e.Silent4) : IdsStep c q i e q' i := .silent silent (.refl _)

/-- So does a host whose table and clock stay. -/
theorem IdsStep.kept {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (silent : e.Silent4) (same : host'.ident4 = host.ident4) (clock : host'.now = host.now) :
    IdsStep c q (hostIds host) e q' (hostIds host') :=
  hostIds_same same clock ▸ .still silent

end IpLayerId4
