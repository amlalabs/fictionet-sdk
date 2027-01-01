import CodecMeaning
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeTrace

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeDiscardedHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # Phase 1 (`Handshake`) discarded arrivals (`segment.decode = ok (.Err decErr)`)

Completes `ArriveObl` for EVERY `Upward (.Transport proto dg)` whose bytes fail
TCP decoding (`segment.decode net bytes = ok (.Err decErr)`), including:
* `ce = true` (`Tcp.take` → `TcpEffect.takeGeneral` → `Arrived.Dropped`, state unchanged up to clock)
* `ce = false` slow-path fallthrough (`Tcp.take` → `TcpEffect.takeGeneral` → `Arrived.Dropped`)
* `ce = false` fast-path pure-ACK (`text = 0`) bad-checksum rejection (`Arrived.Dropped`, rows unchanged)
* `ce = false` fast-path data (`text > 0`) speculative `ring.Ring.copy_into_free` + bad-checksum
  rejection (`Arrived.Dropped`, touching ONLY free bytes of `row.recv_buffer.storage` while
  `row.early.len = 0#usize`, preserving `TcpTopRel` via `copy_into_free_preserves_live`).
-/

/-! ## `ring.Ring.copy_into_free` totality + checksum fold + live-byte preservation -/

theorem copy_into_free_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM)
    (r : ring.Ring B) (sum : fictionet_codec.checksum.Internet) (data : Slice U8)
    (hwf : RingWf lw r)
    (hcnt : 0 < data.length)
    (hroom : r.len.val + data.length ≤ r.size.val) :
    ∃ r' sum',
      ring.Ring.copy_into_free bR bM r sum data = ok (r', sum') ∧
      sum' = data.val.foldl CodecMeaning.ibyte sum ∧
      r'.size = r.size ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      r'.start = r.start ∧
      r'.len = r.len ∧
      ∀ k < r.len.val, ringByteAt lw r' k = ringByteAt lw r k := by
  have hcap_half : r.size.val ≤ Usize.max / 2 := hwf.sized.1
  have hmax_ge : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hsz_data : data.length + 8 ≤ Usize.max := by omega
  obtain ⟨r', sum', hrun, hwf', hlen', hstart, hlenr, hsum, hbytes, -⟩ :=
    TcpLayerTopDataRing.ring_copy_into_free_spec lw r sum data hwf (by omega) hsz_data
  have stored : (lw.view r.storage).val.length = r.size.val := hwf.stored
  have hl : (lw.view r'.storage).val.length = r.size.val := hwf'.stored.trans hlen'
  refine ⟨r', sum', hrun, hsum, UScalar.eq_of_val_eq hlen', hl.trans stored.symm, hstart, hlenr, fun k hk => ?_⟩
  have hcap : 0 < r.size.val := by omega
  have h1 := congrArg (fun l => l[k]?) hbytes
  simp only [TcpLayerTopDataRing.ringBytes, hstart, hlenr] at h1
  rw [TcpLayerTopDataRing.ringSlice_getElem? (s := (lw.view r'.storage).val)
      (by rw [hl]; exact hcap) hk,
    TcpLayerTopDataRing.ringSlice_getElem? (stored.symm ▸ hcap) hk, hl, stored] at h1
  unfold ringByteAt
  dsimp only
  rw [hstart, show (lw.view r'.storage).length = _ from hl, show (lw.view r.storage).length = _ from stored,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1]

variable {M Bf Rn Rw Ow : Type}

end TcpLayerTopHandshakeDiscardedHelpers
