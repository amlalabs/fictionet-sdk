import RouterProofs.Effect.Interface.PlacesAsks

/-! # What Neighbor Discovery has ready depends on its own state only -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

theorem nd_ready_len_same {a b : PLink} {t : U64} {len : Usize} (same : b.nd = a.nd)
    (run : discovery.Link.nd_ready_len Effect.Places.placesMem a t = ok len) :
    discovery.Link.nd_ready_len Effect.Places.placesMem b t = ok len := by
  unfold discovery.Link.nd_ready_len discovery.Link.ready_dad discovery.Link.ready_rs at run ⊢
  rw [same]
  obtain ⟨dad, found, run⟩ := Library.bind_ok_inv run
  rw [found, Std.bind_ok]
  split at run
  · rw [ite_eq_left ‹_›]; exact run
  · obtain ⟨ns, asks, run⟩ := Library.bind_ok_inv run
    rw [ite_eq_right ‹_›, Effect.Interface.places_ready_ns_same same asks, Std.bind_ok]; exact run

end RouterProofs.Top
