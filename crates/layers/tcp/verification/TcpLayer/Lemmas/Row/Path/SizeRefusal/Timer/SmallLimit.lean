import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.FlooredSendMss
import RfcFormTcpCalls

import RfcFormTcpCalls.Bridge
/-! # A size refusal that leaves no room for a segment

`limit_segment` with `Limit::Segment cap` takes `cap - 20` as the path MSS.
When that is below `MIN_SEND_MSS` (48) the row is left as it is
(`limit_segment_small`), and such a limit lowers no path limit in the call
form (`lowersPath_small`: `fixedHeaderLen + minSendMss` is 68).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A limit leaving fewer than 48 octets of segment changes nothing. -/
theorem limit_segment_small (self : conn.Conn B E) (cap : U32) (total header : U16)
    (small : cap.val - 20 < 48) :
    icmp.Conn.limit_segment iR iM eR eM self (.Segment cap) total header = ok self := by
  unfold icmp.Conn.limit_segment
  simp only [lift, bind_ok]
  have capVal : (core.convert.num.FromU64U32.from cap).val = cap.val :=
    core.convert.num.FromU64U32.from_val_eq cap
  have rawVal : (core.num.U64.saturating_sub (core.convert.num.FromU64U32.from cap) 20#u64).val =
      cap.val - 20 := by
    rw [Library.u64_saturating_sub_val, capVal]; rfl
  generalize core.num.U64.saturating_sub (core.convert.num.FromU64U32.from cap) 20#u64 = raw at rawVal ⊢
  have below : raw < conn.MIN_SEND_MSS := by
    have := conn.MIN_SEND_MSS_val; scalar_tac
  rw [ite_eq_left below]

/-- A limit below `fixedHeaderLen + minSendMss` lowers no path limit. -/
theorem lowersPath_small {Message : Type} (lcfg : LocalConfig) (cs : Nat → List (Inc Message))
    (pre : List (HostEv Message)) (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address)
    (limit : Nat) (small : limit - 20 < 48) :
    lowersPath lcfg cs pre nm pair limit = false := by
  unfold lowersPath
  split
  · apply decide_eq_false
    intro ⟨h, _⟩
    simp only [fixedHeaderLen, minSendMss] at h
    omega
  · rfl

end TcpLayerSizeRefusal
