import UdpLayer.Lemmas.QueueEntries

/-! # A queue whose datagrams hold octets is not empty -/

open Aeneas Aeneas.Std fictionet_layer_udp
open UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

theorem queue_not_empty {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {q : Queue M P} {es : List Meta} {metas : Slice Meta} {octets : Slice U8} (view : View refM refP q es metas octets)
    (some_ : 0 < (es.map (·.len.val)).sum) : 0 < q.len.val := by
  rw [view.len, List.length_pos_iff]
  rintro rfl
  exact Nat.lt_irrefl 0 some_

#print axioms queue_not_empty

end UdpLayerTop
