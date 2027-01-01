import DhcpEngine.Lemmas.Server.Setup.Spec
import DhcpEngine.Top.Client.Build
import DhcpEngine.Effect.Builder.Checks
import DhcpEngine.Lemmas.Server.CfgSound
import StorageLaws

/-! # What a program knows of the servers it builds

The top statements speak of every server `Builder::build_in` makes on lawful memory.
`server_build_starts` says that `build` makes no other, `owned_lawful` that the memory it takes from
an allocator is lawful, and `arrays_lawful` that arrays are, as in the docs of `build_in`.
`only_ipv4`: a server has IPv4 subnets alone. `times_ok`: what is kept of each time a program sets.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect (Lasts Says)
open DhcpServerBuild (build_in_ok)
open DhcpServerSetup (row_ok setting_of)

set_option autoImplicit false

namespace DhcpEngineRfc

variable {A M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `Owned<A>`, the memory of the servers that `Builder::build` makes. -/
abbrev owned (A : Type) :=
  server.owned.Owned.Insts.Fictionet_engine_dhcpServerMemoryBlockBindingABlockOfferABlockDeclinedABlockPlaceABlockU8ABlockPoolRowABlockU8ABlockParamRowABlockClientParamRowABlockClassParamRowABlockSubnetParamRowA
    A

/-- `Builder::build_in` makes the server that `Builder::build` made. -/
theorem server_build_starts {clA : core.clone.Clone A} {b : server.builder.Builder A}
    {now : fictionet_core.Time} {s}
    (run : server.builder.Builder.build clA b now = ok (.Ok s)) :
    ∃ arenas, server.builder.Builder.build_in (owned A) b now arenas = ok (.Ok s) := by
  unfold server.builder.Builder.build at run
  obtain ⟨need, -, run⟩ := DhcpEffect.try_ok run
  obtain ⟨memory, -, run⟩ := DhcpServerEffect.bind_ok_iff.1 run
  cases memory with
  | Ok arenas => exact ⟨arenas, run⟩
  | Err => simp at run

/-- Memory from an allocator is lawful. -/
theorem owned_lawful (A : Type) : srvLawful (owned A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact allocated_lawful _ _

/-- Memory of arrays, each of the length that the program gives it. -/
def arrays (bindings offers declined places joined pools values parameters clients classes
    subnets : Usize) :
    server.Memory Unit (Std.Array server.Binding bindings) (Std.Array server.Offer offers)
      (Std.Array server.Declined declined) (Std.Array server.places.Place places)
      (Std.Array U8 joined) (Std.Array server.config.PoolRow pools) (Std.Array U8 values)
      (Std.Array server.config.ParamRow parameters)
      (Std.Array server.config.ClientParamRow clients)
      (Std.Array server.config.ClassParamRow classes)
      (Std.Array server.config.SubnetParamRow subnets) where
  coreconvertAsRefSelf_BindingsSliceBindingInst := Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_BindingsSliceBindingInst := Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_OffersSliceOfferInst := Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_OffersSliceOfferInst := Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_DeclinedSliceDeclinedInst := Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_DeclinedSliceDeclinedInst := Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_PlacesSlicePlaceInst := Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_PlacesSlicePlaceInst := Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_JoinedSliceU8Inst := Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_JoinedSliceU8Inst := Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_PoolsSlicePoolRowInst := Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_PoolsSlicePoolRowInst := Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_ValuesSliceU8Inst := Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_ValuesSliceU8Inst := Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_ParametersSliceParamRowInst := Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_ParametersSliceParamRowInst := Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_ClientParametersSliceClientParamRowInst :=
    Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_ClientParametersSliceClientParamRowInst :=
    Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_ClassParametersSliceClassParamRowInst :=
    Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_ClassParametersSliceClassParamRowInst :=
    Std.Array.Insts.CoreConvertAsMutSlice _ _
  coreconvertAsRefSelf_SubnetParametersSliceSubnetParamRowInst :=
    Std.Array.Insts.CoreConvertAsRefSlice _ _
  coreconvertAsMutSelf_SubnetParametersSliceSubnetParamRowInst :=
    Std.Array.Insts.CoreConvertAsMutSlice _ _

/-- Memory of arrays is lawful. -/
theorem arrays_lawful (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 : Usize) :
    srvLawful (arrays n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Machines.Storage.sliceLawful_array _ _

/-- No server has an IPv6 subnet: `Builder::build_in` refuses a pool on one. -/
theorem only_ipv4 {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} (lawful : srvLawful inst)
    {b : server.builder.Builder A} {now : fictionet_core.Time}
    {arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.Server M B O D Pl J Po Va Pa Cl Cs Su}
    (run : server.builder.Builder.build_in inst b now arenas = ok (.Ok s)) :
    ∀ p ∈ b.settings.pools.val, ∃ octets, p.network.address = .V4 octets := by
  obtain ⟨_, _, config, l, heads, built⟩ := build_in_ok (laws_of lawful) run
  intro p mem
  obtain ⟨r, -, row⟩ := setting_of built.rows.pools.flip mem
  obtain ⟨octets, address, -⟩ := (row_ok row).network
  exact ⟨octets, address⟩

/-- What a server keeps of the times a program set. Each is rounded up to the unit kept: whole
seconds (`Lasts` and `Says` for a lease), and milliseconds for the hold. -/
structure TimesKept (s : server.setup.Settings) (config : server.config.Config) : Prop where
  default_lease : Lasts s.default_lease config.rules.default_lease
  maximum_lease : Lasts s.maximum_lease config.rules.maximum_lease
  offer_hold : config.rules.offer_hold_ms.val =
    s.offer_hold.seconds.val * 1000 + (s.offer_hold.nanoseconds.val + 999999) / 1000000
  decline_probation : config.rules.decline_probation_s.map (·.val) =
    s.decline_probation.map fun t => t.seconds.val + if t.nanoseconds.val = 0 then 0 else 1
  pools : List.Forall₂ (fun p r => Option.Rel Says p.renewal_time r.renewal_time ∧
    Option.Rel Says p.rebinding_time r.rebinding_time) s.pools.val config.pools.val

/-- The configuration that a server is made with holds the times that the program set, each rounded
up. -/
theorem times_ok {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} (lawful : srvLawful inst)
    {b : server.builder.Builder A} {now : fictionet_core.Time}
    {arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.Server M B O D Pl J Po Va Pa Cl Cs Su}
    (run : server.builder.Builder.build_in inst b now arenas = ok (.Ok s)) :
    ∃ config, server.Kept.view inst s.kept = ok config ∧ TimesKept b.settings config := by
  obtain ⟨_, _, config, l, heads, built⟩ := build_in_ok (laws_of lawful) run
  exact ⟨config, built.view, {
    default_lease := built.rules.default_lease
    maximum_lease := built.rules.maximum_lease
    offer_hold := built.rules.offer_hold.2
    decline_probation := built.rules.probation
    pools := built.rows.pools.imp fun _ _ row => ⟨(row_ok row).renewal, (row_ok row).rebinding⟩ }⟩

end DhcpEngineRfc
