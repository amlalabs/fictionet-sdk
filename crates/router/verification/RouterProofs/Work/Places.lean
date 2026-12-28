import FictionetRouterCounted.places_CONFIG
import FictionetRouterCounted.places_empty

/-! # Work bounds for `places`

Counted step bounds for the router link configuration and empty link arenas. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace RouterProofs.Work.Places

/-- Step bound for `places::CONFIG`. -/
theorem config_work :
    Bounded fictionet_router.Counted.places.CONFIG fictionet_router.Counted.places.CONFIG.cost :=
  fictionet_router.Counted.places.CONFIG.bounded

/-- Step bound for `places::empty`. -/
theorem empty_work :
    Bounded fictionet_router.Counted.places.empty fictionet_router.Counted.places.empty.cost :=
  fictionet_router.Counted.places.empty.bounded

end RouterProofs.Work.Places
