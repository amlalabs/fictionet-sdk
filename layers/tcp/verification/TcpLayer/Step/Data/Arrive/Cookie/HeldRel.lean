import TcpLayer.Step.Data.Arrive.Cookie.Held
import TcpLayer.Lemmas.Cookie.SlotCongr
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Host.SendOfOwedOk

/-! # A held cookie confirmation, over the relation (RFC 4987 §3.6)

The step starts where `take_general`'s second lookup found nothing: on the
host `B` the relation holds of, clocked to `eff`, `find_for` answers none and
`cookie_overflow` answers `Dropped` (`held`). Both no-row exits of
`take_general` reach it: the plain one (`B` the host before the call) and the
one after the tick closed the row the first lookup found (`B` the host the
tick left, already at `eff`). Nothing is sent and the host is only clocked;
the log gains `HostEv.cookieHeld t a` at the call's time.

The host form's rule for the event is read at the relation's own reading
(`step_host_non_conn_with_rec`): no TCB and no record in LISTEN takes the pair
(the second lookup), a live passive connection keeps the port
(`persistent_slot_kept`), and the segment confirms a cookie of the key's tag
(`cookieHeld_evOk`). The key is the relation's (`cookie_key_sync`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerStepCookieHeld

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The cookie key of a relation whose host has a codec is that codec's key. -/
theorem cookieKey_of_codec {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {codec : cookie.CookieCodec}
    (clock : ClockInv mem laws config key cookieKey deviceMtu s l) (keyed : s.cookies = some codec) :
    cookieKey = some codec.key := by
  have sync := clock.cookie_key_sync
  rw [keyed] at sync
  cases cookieKey with
  | none => cases sync
  | some k =>
    simp only [tcpCodecs, Option.some.injEq] at sync
    subst sync
    rfl

end TcpLayerStepCookieHeld
