import TcpLayer.Lemmas.Row.Path.SizeRefusal.LimitSegment
import RfcFormTcpCalls.Bridge
/-! # A size refusal that leaves no room for a segment

`limit_segment` with `Limit::Segment cap` takes `cap - 20` as the path MSS.
When that is below `MIN_SEND_MSS` (48) the row is left as it is
(`limit_segment_small`), and such a limit lowers no path limit in the call
form (`lowersPath_small`: `fixedHeaderLen + leastDeviceMss` is 68).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A limit leaving fewer than 28 octets of segment changes nothing. -/
theorem limit_segment_small (self : conn.Conn B E) (cap : U32) (total header : U16)
    (small : cap.val - 20 < 28) :
    icmp.Conn.limit_segment iR iM eR eM self (.Segment cap) total header = ok self := by
  obtain ⟨_, -, eq⟩ := limit_segment_eq iR iM eR eM self cap total header
  rw [eq, ite_eq_left small]

/-- A limit below `fixedHeaderLen + leastDeviceMss` lowers no path limit. -/
theorem lowersPath_small {Message : Type} (config : HostForm.NamedConfig) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address)
    (limit : Nat) (small : limit - 20 < 28) :
    lowersPath config cs pre nm pair limit = false := by
  unfold lowersPath
  split
  · apply decide_eq_false
    intro ⟨h, _⟩
    simp only [fixedHeaderLen, leastDeviceMss] at h
    omega
  · rfl

end TcpLayerSizeRefusal
