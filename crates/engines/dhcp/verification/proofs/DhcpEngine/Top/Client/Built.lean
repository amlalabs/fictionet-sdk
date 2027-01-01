import DhcpEngine.Effect.Client.CatalogRows
import DhcpEngine.Effect.Client.FallbackRow
import DhcpEngine.Effect.Client.HostContextStandard
import DhcpEngine.Effect.Client.SpanOctets
import DhcpEngine.Effect.Dhcp.IndexNew
import DhcpEngine.Effect.Queue.Queued
import DhcpEngine.Top.Check

/-! # A client the crate's own builder makes

`build_ok`: `Builder::build_in` makes a client for `sampleBuilder` on the
memory `Builder::build` takes, of the lengths `layout` answers. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineCheck
open Machines.Storage (SliceLawful)

namespace DhcpClientCheck

/-- The settings of a new builder for an Ethernet address of six times `octet`. -/
def sampleBuilder (octet : U8) : builder.Builder Unit :=
  { limits := { offers := 4#usize, outputs := 8#usize }
    settings := DhcpBuild.settings (.Ethernet (Array.repeat 6#usize octet)), allocator := () }

/-- Memory of the lengths `layout` answers for `sampleBuilder`. -/
def builderArenas : Arenas (Slice U8) Own Offers Outputs Values Vendors Values :=
  DhcpBuild.arenas (block 4 none) (block 8 none) (block 0 0#u8) (block 0 DhcpBuild.span)
    (block 65507 0#u8)

theorem empty_len (T : Type) : Slice.len (Slice.from ([] : List T) (by simp)) = 0#usize :=
  UScalar.eq_of_val_eq (by simp)

/-! ## The settings pass the builder's checks -/

theorem waits_ok (octet : U8) :
    ∃ waits, builder.waits (sampleBuilder octet).settings = ok (.Ok waits) := by
  have most : (4611686018427387904#u64 / 1000#u64 : Result U64) = ok 4611686018427387#u64 := rfl
  have up : (UScalar.cast .U64 0#u32 + 999999#u64 : Result U64) = ok 999999#u64 := rfl
  have part : (999999#u64 / 1000000#u64 : Result U64) = ok 0#u64 := rfl
  have none_ : (0#u64 * 1000#u64 : Result U64) = ok 0#u64 := rfl
  have none' : (0#u64 + 0#u64 : Result U64) = ok 0#u64 := rfl
  have minute : (60#u64 * 1000#u64 : Result U64) = ok 60000#u64 := rfl
  have minute' : (60000#u64 + 0#u64 : Result U64) = ok 60000#u64 := rfl
  simp [builder.waits, setup.LeaseTime.carried, setup.LeaseTime.span, setup.TimeSpan.of,
    setup.TimeSpan.carried, core.time.Duration.as_secs, core.time.Duration.subsec_nanos,
    core.num.U64.saturating_add_val_eq, UScalar.cast_fromBool_val_eq, setup.TimeSpan.milliseconds,
    setup.TimeSpan.whole_seconds, DhcpAddress.max_eq,
    DhcpEngineClient.limit_eq, sampleBuilder, lift, most, up, part, none_, none', minute, minute']

theorem requests_ok (octet : U8) :
    builder.requests (sampleBuilder octet).settings = ok (.Ok ()) := by
  simp [builder.requests, sampleBuilder, builder.MESSAGE_LEAST]

theorem identity_ok (octet : U8) :
    builder.identity (sampleBuilder octet).settings = ok (.Ok ()) := by
  have six : Slice.len (Array.repeat 6#usize octet).to_slice = 6#usize :=
    UScalar.eq_of_val_eq (by simp)
  simp [builder.identity, sampleBuilder, setup.Hardware.length, lift, six,
    builder.HARDWARE_MOST]

theorem fallback_ok (octet : U8) :
    builder.fallback (sampleBuilder octet).settings = ok (.Ok ()) := by
  have none_ : builder.other_code Parameter.Insts.Fictionet_engine_dhcpSetupCoded
      (Slice.from [] (by simp)) = ok none := by
    rw [builder.other_code, builder.other_code_loop]
    simp
  simp [builder.fallback, sampleBuilder, none_, DhcpEffect.standard_keepalive_interval,
    builder.KEEPALIVE_LEAST_S]

theorem sends_ok (octet : U8) :
    builder.sends_fit (sampleBuilder octet).settings = ok (.Ok ()) := by
  have run : builder.sends_fit (sampleBuilder octet).settings ⦃ fun r => r = .Ok () ⦄ := by
    unfold builder.sends_fit
    simp only [sampleBuilder, setup.Hardware.length, builder.id_octets,
      builder.lease_octets, builder.list_octets, lift, DhcpBuild.settings, bind_ok]
    step*
    all_goals simp [dhcp.MIN_MESSAGE, MAX_SEND] at *
    all_goals scalar_tac
  obtain ⟨r, fits, rfl⟩ := DhcpEffect.ok_of_spec run
  exact fits

theorem checked_ok (octet : U8) :
    ∃ waits, builder.Builder.checked (sampleBuilder octet) = ok (.Ok waits) := by
  obtain ⟨waits, spans⟩ := waits_ok octet
  have offers : ¬ (sampleBuilder octet).limits.offers < builder.OFFERS_LEAST := by
    simp [sampleBuilder, builder.OFFERS_LEAST]
  have outputs : ¬ (sampleBuilder octet).limits.outputs < builder.OUTPUTS_LEAST := by
    simp [sampleBuilder, builder.OUTPUTS_LEAST]
  exact ⟨waits, by
    simp only [builder.Builder.checked, offers, outputs, ↓reduceIte, requests_ok, identity_ok,
      fallback_ok, sends_ok, spans, Library.result_branch_ok, bind_ok]⟩

theorem layout_ok (octet : U8) :
    builder.Builder.layout (sampleBuilder octet) =
      ok { offers := 4#usize, outputs := 8#usize, values := 0#usize, vendors := 0#usize,
           scratch := dhcp.MAX_MESSAGE } := by
  have total : setup.total (Slice.from [] (by simp)) 0#usize 0#usize = ok 0#usize := by
    rw [setup.total]; simp
  have none_ : core.num.Usize.saturating_add 0#usize 0#usize = 0#usize :=
    UScalar.eq_of_val_eq (by simp [core.num.Usize.saturating_add_val_eq])
  simp [builder.Builder.layout, sampleBuilder, setup.Settings.octets, setup.length, empty_len,
    total, lift, none_]

/-! ## The client -/

/-- The settings of `sampleBuilder` hold no list, so the copy writes nothing. -/
theorem store_ok (octet : U8) (opened : fictionet_core.Time) (waits : setup.Waits) (values : Slice U8)
    (vendors : Slice server.config.Span) :
    ∃ config, setup.Settings.store (sampleBuilder octet).settings opened waits values vendors =
        ok (config, values, vendors) ∧
      config.defaults = { start := 0#usize, length := 0#usize } := by
  obtain ⟨address, addressed⟩ : ∃ r,
      setup.address (.Ethernet (Array.repeat 6#usize octet)) = ok r := by
    have run : setup.address (.Ethernet (Array.repeat 6#usize octet)) ⦃ fun _ => True ⦄ := by
      unfold setup.address
      simp only
      step*
    obtain ⟨r, h, -⟩ := DhcpEffect.ok_of_spec run
    exact ⟨r, h⟩
  have none_ : (0#usize + 0#usize : Result Usize) = ok 0#usize := by
    obtain ⟨z, h, e⟩ := DhcpEffect.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 0#usize) (by simp))
    rw [h, UScalar.eq_of_val_eq (show z.val = (0#usize).val from e)]
  have octets : setup.write (Slice.from [] (by simp)) values 0#usize =
      ok (({ start := 0#usize, length := 0#usize }, 0#usize), values) := by
    unfold setup.write
    rw [setup.write_loop]
    simp [empty_len, none_]
  have codes : setup.write_codes Parameter.Insts.Fictionet_engine_dhcpSetupCoded
      (Slice.from [] (by simp)) values 0#usize =
        ok (({ start := 0#usize, length := 0#usize }, 0#usize), values) := by
    unfold setup.write_codes
    rw [setup.write_codes_loop]
    simp [empty_len, none_]
  have classes : setup.write_each
      (core.convert.AsRefShared (Slice.Insts.CoreConvertAsRefSlice U8)) (Slice.from [] (by simp))
      vendors values 0#usize = ok (vendors, values) := by
    unfold setup.write_each
    rw [setup.write_each_loop]
    simp [empty_len]
  obtain ⟨ms, read, -⟩ := Machines.as_millis_spec opened
  unfold setup.Settings.store
  simp [sampleBuilder, addressed, read, setup.identifier, setup.write_maybe, setup.write_addresses,
    octets, codes, classes]
  exact ⟨_, rfl, rfl⟩

theorem client_ok {B M O Q V W S : Type} {inst : Memory M B O Q V W S}
    (outputs : SliceLawful inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
      inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst)
    (values : SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
      inst.coreconvertAsMutSelf_ValuesSliceU8Inst)
    (vendors : SliceLawful inst.coreconvertAsRefSelf_VendorsSliceSpanInst
      inst.coreconvertAsMutSelf_VendorsSliceSpanInst)
    (octet : U8) (opened : fictionet_core.Time) (waits : setup.Waits) (arenas : Arenas B M O Q V W S)
    {slots : Slice (Option (Output B))}
    (slots_ : inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst.as_ref arenas.outputs =
      ok slots)
    {bytes : Slice U8} {rows : Slice server.config.Span}
    (readV : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref arenas.values = ok bytes)
    (readW : inst.coreconvertAsRefSelf_VendorsSliceSpanInst.as_ref arenas.vendors = ok rows)
    (emptyV : bytes.len = 0#usize) (emptyW : rows.len = 0#usize) :
    ∃ c, builder.client inst opened (sampleBuilder octet).settings waits arenas
      { offers := 4#usize, outputs := 8#usize, values := 0#usize, vendors := 0#usize,
        scratch := dhcp.MAX_MESSAGE } = ok (.Ok c) ∧
      Queued inst slots.val.length c.outputs [] := by
  obtain ⟨v, vback, hv, vals, back⟩ := values arenas.values
  obtain ⟨w, wback, hw, vends, -⟩ := vendors arenas.vendors
  obtain ⟨q, new, holds⟩ := RingProofs.new_spec outputs slots_
  obtain ⟨index, indexed⟩ := DhcpEffect.index_new_ok
  obtain ⟨config, stored, codes⟩ := store_ok octet opened waits v w
  obtain ⟨o, view, octets⟩ := DhcpEngineClient.span_octets_spec v config.defaults
  have empty : Slice.len o = 0#usize :=
    UScalar.eq_of_val_eq (by simp [octets, codes, DhcpEngineSend.spanOctets])
  obtain ⟨rows, catalog⟩ :=
    DhcpEffect.catalog_rows_loop_ok o config.host 8 Codes.NONE 0#usize rfl
  have mask : setup.address_at (sampleBuilder octet).settings.defaults 0#usize = ok none := by
    simp [setup.address_at, sampleBuilder]
  obtain rfl := DhcpEffect.ok_inj (hv.symm.trans readV)
  obtain rfl := DhcpEffect.ok_inj (hw.symm.trans readW)
  have small : 0#usize ≠ core.num.Usize.MAX := by scalar_tac
  unfold builder.client
  simp only [vals, vends, bind_ok, uncurry_apply_pair, emptyV, emptyW, bne_self_eq_false,
    Bool.false_eq_true, small, ↓reduceIte, builder.table, Library.result_branch_ok,
    stored, back v rfl, view,
    DhcpEffect.fallback_row_of_empty o empty, mask, catalog_rows, catalog, new, indexed,
    DhcpAddress.broadcast_eq]
  exact ⟨_, rfl, outputs, holds⟩

/-- `Builder::build_in` makes the client, with 8 places for outputs. -/
theorem build_ok (octet : U8) (opened : fictionet_core.Time) :
    ∃ c, builder.Builder.build_in sampleMemory (sampleBuilder octet) opened builderArenas = ok (.Ok c) ∧
      Queued sampleMemory 8 c.outputs [] := by
  obtain ⟨waits, checked⟩ := checked_ok octet
  have long {T : Type} (n : Nat) (x : T) (h : n ≤ 4294967295) {m : Usize} (same : m.val = n) :
      Slice.len (block n x h).slice = m := UScalar.eq_of_val_eq (by simp [block, same])
  have read {T : Type} (b : fictionet_block.block.Block T Unit) :
      fictionet_block.block.Block.Insts.CoreConvertAsRefSlice.as_ref b = ok b.slice := rfl
  have offers : Slice.len builderArenas.offers.slice = 4#usize := long 4 _ (by decide) rfl
  have outputs : Slice.len builderArenas.outputs.slice = 8#usize := long 8 _ (by decide) rfl
  have values : Slice.len builderArenas.values.slice = 0#usize := long 0 _ (by decide) rfl
  have vendors : Slice.len builderArenas.vendors.slice = 0#usize := long 0 _ (by decide) rfl
  have scratch : Slice.len builderArenas.scratch.slice = dhcp.MAX_MESSAGE :=
    long 65507 _ (by decide) DhcpEffect.max_message_val
  obtain ⟨c, made, queue⟩ := client_ok (inst := sampleMemory) (block_lawful _) (block_lawful _)
    (block_lawful _) octet opened waits builderArenas rfl rfl rfl values vendors
  rw [show builderArenas.outputs.slice.val.length = 8 from block_length 8 none (by decide)] at queue
  refine ⟨c, ?_, queue⟩
  unfold builder.Builder.build_in
  simp only [checked, layout_ok, Library.result_branch_ok, builder.table, bind_ok, read, offers,
    outputs, values, vendors, scratch, ↓reduceIte, made]

end DhcpClientCheck
