import DhcpEngine.Effect.Returns.Arenas
import DhcpEngine.Effect.Returns.Checks
import DhcpEngine.Effect.Returns.Store
import DhcpEngine.Effect.Builder.BuildIn
import DhcpEngine.Effect.Client.CatalogRows
import DhcpEngine.Effect.Client.SpanOctets
import DhcpEngine.Effect.Dhcp.IndexNew

/-! # Construction on caller-owned memory always returns -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S : Type} {inst : Memory M B O Q V W S}

private theorem table_returns (t : builder.Table) (n m : Usize) :
    ∃ answer, builder.table t n m = ok answer := by
  rw [builder.table]
  split <;> exact ⟨_, rfl⟩

private theorem address_at_returns (params : Slice Parameter) (row : Usize) :
    ∃ answer, setup.address_at params row = ok answer := by
  rw [setup.address_at]
  split
  · exact ⟨_, rfl⟩
  obtain ⟨p, get, -⟩ := Library.ok_of_spec (Slice.index_usize_spec params row (by scalar_tac))
  rw [get, bind_ok]
  cases p.value <;> simp

private theorem client_returns (calls : BuilderCalls inst) (s : setup.Settings) (opened : fictionet_core.Time)
    (waits : setup.Waits) (arenas : Arenas B M O Q V W S) (size : builder.Layout)
    (checked : DhcpEffect.Checked s waits)
    (values : size.values.val < Usize.max → valueBytes s = size.values.val)
    (vendors : size.vendors.val = s.recognized_vendors.val.length) :
    ∃ out, builder.client inst opened s waits arenas size = ok out := by
  obtain ⟨⟨v, back⟩, bytes⟩ := calls.writeValues arenas.values
  obtain ⟨⟨rows, wback⟩, spans⟩ := calls.writeVendors arenas.vendors
  simp only [builder.client, bytes, spans, bind_ok, uncurry_apply_pair]
  split
  · exact ⟨_, rfl⟩
  next eq =>
  split
  · exact ⟨_, rfl⟩
  next small =>
  refine try_returns (table_returns _ _ _) ?_
  rintro ⟨⟩ valid
  have fit := values (by scalar_tac)
  have width : v.val.length = size.values.val := by simpa using eq
  have count := DhcpEffect.table_ok valid
  obtain ⟨result, store⟩ := store_returns s opened waits v rows checked
    (fit.trans width.symm) (vendors.symm.trans (congrArg UScalar.val count.symm))
  rcases result with ⟨cfg, vals, rows'⟩
  obtain ⟨read, view⟩ := calls.values (back vals)
  obtain ⟨codes, code, -⟩ := DhcpEngineClient.span_octets_spec read cfg.defaults
  obtain ⟨broadcast, br⟩ := DhcpEffect.fallback_row_returns codes 28#u8
  obtain ⟨mask, mr⟩ := DhcpEffect.fallback_row_returns codes 1#u8
  obtain ⟨address, addr⟩ := address_at_returns s.defaults mask
  obtain ⟨host, catalog⟩ := DhcpEffect.catalog_rows_loop_ok codes cfg.host 8 Codes.NONE 0#usize rfl
  obtain ⟨q, new⟩ := ring_returns calls arenas.outputs
  obtain ⟨index, indexed⟩ := DhcpEffect.index_new_ok
  simp only [store, bind_ok, uncurry_apply_pair, view, code, br, mr, addr, catalog_rows, catalog,
    new, indexed, DhcpAddress.broadcast_eq]
  exact ⟨_, rfl⟩

/-- Every builder, every time and every arena, including wrong lengths. -/
theorem build_in_returns (calls : BuilderCalls inst) (b : builder.Builder A)
    (opened : fictionet_core.Time) (arenas : Arenas B M O Q V W S) :
    ∃ out, builder.Builder.build_in inst b opened arenas = ok out := by
  rw [builder.Builder.build_in]
  refine try_returns (checked_returns b) ?_
  intro waits valid
  obtain ⟨size, layout, values, vendors⟩ := layout_returns b
  obtain ⟨o, offers⟩ := calls.offers arenas.offers
  obtain ⟨q, outputs⟩ := calls.outputs arenas.outputs
  obtain ⟨v, bytes⟩ := calls.values arenas.values
  obtain ⟨w, rows⟩ := calls.vendors arenas.vendors
  obtain ⟨sc, scratch⟩ := calls.scratch arenas.scratch
  simp only [layout, offers, outputs, bytes, rows, scratch, bind_ok]
  iterate 5
    refine try_returns (table_returns _ _ _) ?_
    intro _ _
  exact client_returns calls b.settings opened waits arenas size (DhcpEffect.checked_ok valid)
    values vendors

end DhcpReturns
