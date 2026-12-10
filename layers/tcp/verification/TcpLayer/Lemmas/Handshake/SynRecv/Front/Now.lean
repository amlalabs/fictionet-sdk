import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # A row's clock moved forward keeps `TcpTopRel`

`rel_row_now_bump`: a host that differs from one in `TcpTopRel` only by a
row whose clock moved forward (`row.now ≤ n' ≤` the host clock), with the
same log, is in `TcpTopRel` too. It is the state-generic form of the clock
step `tick_row_for_take` and `arrive_row_with` make before a row takes a
segment (`TcpLayerTopTimersTickFrame.rel_of_slot_update` with
`TcpLayerTopTimersTickNow.slotInv_now_bump`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvFrontNow

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

theorem rel_row_now_bump {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {n' : U64}
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ { row with now := n' })
    (hro : s'.reports_owed = s.reports_owed) (hao : s'.advice_owed = s.advice_owed)
    (hle : row.now.val ≤ n'.val) (hclk : n'.val ≤ s.clock.val)
    [noCookie : NoCookieKey cookieKey] :
    TcpTopRel mem laws config key cookieKey s' l h := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (rel_of_slot_update hRel hslot hup (fun h0 => by rw [hro]; exact h0)
    (fun h0 => by rw [hao]; exact h0) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
    (fun _ _ _ hsi => slotInv_host (TcpLayerTopTimersTickNow.slotInv_now_bump hsi hle hclk) hup.clock
      (fun h0 => by rw [hro]; exact h0) (fun h0 => by rw [hao]; exact h0)))

/-- `rel_row_now_bump` at a named witness `cs`: the witness is kept. -/
theorem rel_row_now_bump_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {n' : U64} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ { row with now := n' })
    (hro : s'.reports_owed = s.reports_owed) (hao : s'.advice_owed = s.advice_owed)
    (hle : row.now.val ≤ n'.val) (hclk : n'.val ≤ s.clock.val)
    [noCookie : NoCookieKey cookieKey] :
    TcpTopRel mem laws config key cookieKey s' l h ∧ RowsInv mem laws config key cookieKey s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (rel_of_slot_update_with_records hRel hR hRows hnb hdue hslot hup
    (fun h0 => by rw [hro]; exact h0)
    (fun h0 => by rw [hao]; exact h0) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
    (fun hsi => slotInv_host (TcpLayerTopTimersTickNow.slotInv_now_bump hsi hle hclk) hup.clock
      (fun h0 => by rw [hro]; exact h0) (fun h0 => by rw [hao]; exact h0)))

#print axioms rel_row_now_bump
#print axioms rel_row_now_bump_with

end TcpLayerTopHandshakeSynRecvFrontNow
