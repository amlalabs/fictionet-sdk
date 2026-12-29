import FictionetRouterCounted.places_CONFIG
import FictionetLayerLinkCounted.memory_ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32_router

/-! # Work bounds for `places`

Counted step bounds for the router link configuration and empty link arenas. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace RouterProofs.Work.Places

/-- Step bound for `places::CONFIG`. -/
theorem config_work :
    Bounded fictionet_router.Counted.places.CONFIG fictionet_router.Counted.places.CONFIG.cost :=
  fictionet_router.Counted.places.CONFIG.bounded

/-- Step bound for `Arenas::router`. -/
theorem empty_work :
    Bounded fictionet_layer_link.Counted.memory.ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.router fictionet_layer_link.Counted.memory.ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.router.cost :=
  fictionet_layer_link.Counted.memory.ArenasRouterLinkArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.router.bounded

end RouterProofs.Work.Places
