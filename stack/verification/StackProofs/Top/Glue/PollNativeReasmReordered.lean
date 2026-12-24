import IpLayer.Top.Fragment.FullTable
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv

/-! The IP invariants read the RFC reassembly table by its entries, not by their order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB} {q : Whole.State}
  {entries : List (Key × Reassembly)}

theorem IpNativeEvolvedInv.reasm_reordered (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (same : ∀ e, e ∈ entries ↔ e ∈ q.reasm) (distinct : entries.Pairwise fun a b => a.1 ≠ b.1) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s { q with reasm := entries } :=
  { h with
    pmax := h.pmax.frame rfl rfl rfl
    reasm := let ⟨cfg, table⟩ := h.reasm; ⟨cfg, table.reordered same distinct⟩
    sound := fun k r held => h.sound k r ((same _).mp held)
    v4Live := fun src dst proto id r held => h.v4Live src dst proto id r ((same _).mp held) }

theorem IpEvolvedInv.reasm_reordered (h : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (same : ∀ e, e ∈ entries ↔ e ∈ q.reasm) (distinct : entries.Pairwise fun a b => a.1 ≠ b.1) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 s { q with reasm := entries } :=
  { h.toNative.reasm_reordered same distinct with cfgOk := h.cfgOk }

#print axioms IpNativeEvolvedInv.reasm_reordered
#print axioms IpEvolvedInv.reasm_reordered

end StackGlue.Poll
