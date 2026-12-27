import FictionetCore.Groups.layer_Header
import FictionetCore.Groups.layer_Layer_deferred_default
import FictionetCore.Groups.layer_Layer_deferred_for_default
import FictionetCore.Groups.layer_Layer_failed_v6_default
import FictionetCore.Groups.layer_Layer_forward_prepared_refusal_default
import FictionetCore.Groups.layer_Layer_lower_progress_default
import FictionetCore.Groups.layer_Layer_resolving_v6_default
import FictionetCore.Groups.layer_Layer_take_failed_v6_default
import FictionetCore.Groups.layer_Layer_unblocked_default
import FictionetCore.Groups.layer_Layer_waiting_for_v6_default
import FictionetCore.Groups.layer_Layer_want_retry_default

/-! # The builder of `fictionet_core.layer.Header`

The one place proofs and checks build a `Header` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- The header a layer asks the layer below to leave room for: `len` octets for `requested` (`least` `0` by default). -/
@[simp] abbrev header
    {R : Type}
    (len : Usize)
    (requested : R)
    (least : Usize := 0#usize) :
    fictionet_core.layer.Header R :=
  { len := len,
    requested := requested,
    least := least }

end UdpBuild
