import LayerLinkAcceptance.InUse
import LinkLayer.Top.New
import LinkLayer.Top.Nd.Bridge

/-! # The constructor at the configurations of the stack, and how many IPv4 addresses it has room for -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkInUse

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem length_eq {α : Type} {n : Usize} (a : Std.Array α n) : Slice.len a.to_slice = n :=
  UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice])

/-- The configurations of the stack are taken on every medium, for every MTU of 68 to 65535 octets. -/
theorem new_host (neighbours neighbours6 : Usize) (arenas : lm.Arenas) (medium : Medium) (address : Std.Array U8 6#usize)
    (sources : Sources) (mtu : U32) (rows : neighbours.val = arenas.neighbours.val.length) (some4 : 0 < neighbours.val)
    (cache : neighbours6.val = arenas.neighbours6.val.length) (some6 : nd.ROUTERS6.val < neighbours6.val)
    (room : neighbours.val + neighbours6.val + memory.Config.DEFAULT.upward_notices.val ≤ arenas.owed_up.val.length)
    (least : 68 ≤ mtu.val) (most : mtu.val ≤ 65535) (valid : LinkEffect.isInvalidEthAddress medium address = false) :
    ∃ s, Link.new lm.mem { memory.Config.DEFAULT with neighbours, neighbours6 } arenas medium address sources mtu =
      ok (some s) := by
  obtain ⟨layout, laid, fit⟩ := host_fits arenas rows some4 cache some6 room
  obtain ⟨made, ran, some_⟩ := link_new_answers laid fit
    (by simp [LinkEffect.default_config_eq, LinkEffect.unreachable_default_ms_eq]) medium address sources mtu
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp (some_.mpr ⟨least, most, valid⟩)
  exact ⟨s, ran⟩

/-- A host's memory has four places for IPv4 addresses, so no more are configured. -/
theorem addresses_le_four {config : memory.Config} {arenas : lm.Arenas} {layout : memory.Layout}
    (laid : memory.layout config = ok layout) (fit : memory.Arenas.fit lm.mem arenas layout = ok true) :
    config.addresses.val ≤ 4 := by
  unfold memory.layout at laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  obtain ⟨_, -, laid⟩ := Library.bind_ok_inv laid
  rw [ok.injEq] at laid
  subst laid
  unfold memory.Arenas.fit at fit
  simp only [link_places, Std.bind_ok, length_eq] at fit
  by_contra more
  have over : 4#usize < config.addresses := by
    show (4#usize).val < config.addresses.val
    have : (4#usize : Usize).val = 4 := rfl
    omega
  simp [over] at fit

end LinkInUse
