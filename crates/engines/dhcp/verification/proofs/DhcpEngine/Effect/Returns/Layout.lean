import DhcpEngine.Effect.Returns.VendorSize
import FictionetEngineDhcp.Groups.builder_Builder_layout

/-! # The layout leaves room for each part of the copy -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

def idBytes : ClientId → Nat
  | .Octets x => x.val.length
  | _ => 0

def listBytes {T : Type} : Option (Slice T) → Nat
  | some x => x.val.length
  | none => 0

def valueBytes (s : setup.Settings) : Nat :=
  idBytes s.client_id + listBytes s.request_list + listBytes s.vendor_class +
    4 * listBytes s.accept_servers + s.require_options.val.length + s.defaults.val.length +
    vendorBytes s.recognized_vendors.val

private theorem length_returns (xs : Option (Slice U8)) :
    ∃ n, setup.length xs = ok n ∧ n.val = listBytes xs := by
  cases xs <;> exact ⟨_, rfl, rfl⟩

theorem octets_returns (s : setup.Settings) :
    ∃ n, s.octets = ok n ∧ (n.val < Usize.max → valueBytes s = n.val) := by
  obtain ⟨p, pr, pv⟩ := length_returns s.request_list
  obtain ⟨v, vr, vv⟩ := length_returns s.vendor_class
  obtain ⟨t, tr, tv⟩ := total_returns s.recognized_vendors
  rw [UScalar.max_USize_eq] at tv
  have zero : (0#usize).val = 0 := rfl
  simp only [listBytes] at pv vv
  unfold setup.Settings.octets valueBytes
  cases s.client_id <;> cases s.accept_servers <;>
    simp only [pr, vr, tr, lift, bind_ok] <;>
    refine ⟨_, rfl, ?_⟩ <;>
    simp only [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, idBytes, listBytes,
      pv, vv, Slice.len_val, Slice.length, zero] <;>
    intro fits <;> rw [tv (by omega)] <;> omega

theorem layout_returns {A : Type} (b : builder.Builder A) :
    ∃ size, b.layout = ok size ∧
      (size.values.val < Usize.max → valueBytes b.settings = size.values.val) ∧
      size.vendors.val = b.settings.recognized_vendors.val.length := by
  obtain ⟨n, run, exactSize⟩ := octets_returns b.settings
  rw [builder.Builder.layout, run, bind_ok]
  exact ⟨_, rfl, exactSize, rfl⟩

end DhcpReturns
