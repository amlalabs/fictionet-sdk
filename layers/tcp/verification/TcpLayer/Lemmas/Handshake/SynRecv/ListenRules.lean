import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Scoreboard

/-! # A record's listening entries read off the rows

* `stateOf_listening_some`: a listening entry of a record is the binding its
  latest passive OPEN awaits;
* `listening_row`: every listening entry of a record is a LISTEN row's.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvListenRules

/-- A listening entry of `stateOf` is the binding it was given. -/
theorem stateOf_listening_some {M : Type} (cs : List (Inc M)) (k : Nat)
    (awo : Option (Lookup.Awaits AddressesRoutes.Address)) (aw : Lookup.Awaits AddressesRoutes.Address)
    (h : aw ∈ (stateOf cs k awo).listening) : awo = some aw := by
  unfold stateOf at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · split at h
        · split at h
          · simp only [List.mem_singleton] at h
            subst h
            rfl
          · simp at h
        · split at h <;> simp at h
      · simp at h

/-- A next log with no own events yet that is past `Phase.start` (a resumed
TIME-WAIT log) listens on nothing. -/
theorem stateOf_next_listening_nil {M : Type} (init : List (Inc M)) (inc1 d : Inc M) (k : Nat)
    (aw : Option (Lookup.Awaits AddressesRoutes.Address))
    (hk : TcpLayerTopHandshakeHostLog.totalOwn (init ++ [inc1]) = k) (hd : d.own = [])
    (hph : phase d.agreed d.proto ≠ .start) :
    (stateOf (init ++ [inc1, d]) k aw).listening = [] := by
  have hcur : current (init ++ [inc1, d]) k = some (d, d.carried ++ d.own.take 0) := by
    have heq : init ++ [inc1, d] = (init ++ [inc1]) ++ [d] := by simp
    rw [heq, ← hk, TcpLayerTopHandshakeHostLog.current_append_right _ [d] (by simp) (Nat.le_refl _),
      Nat.sub_self]
    rfl
  have hlog : d.carried ++ d.own.take 0 = d.carried ++ d.own := by rw [hd]; rfl
  unfold stateOf
  rw [hcur]
  dsimp only
  rw [hlog]
  split
  · rfl
  · split
    · rename_i h2
      exact absurd (beq_iff_eq.mp h2) hph
    · rfl

variable {M Bf Rn Rw Ow : Type}

/-- Every listening entry of a record is the binding of a LISTEN row. -/
theorem listening_row {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    {nm' : Nat} {aw' : Lookup.Awaits AddressesRoutes.Address}
    (h : aw' ∈ (recordAt cs (toHostLog l) nm').listening) :
    ∃ j r2, SlotSome mem s j r2 ∧ r2.state = .Listen ∧
      (⟨boundToAddr r2.bound, UInt16.ofNat r2.ends.local_port.val, none⟩ :
        Lookup.Awaits AddressesRoutes.Address) = aw' := by
  have haw : awaitsAt nm' (toHostLog l) = some aw' := stateOf_listening_some _ _ _ _ h
  have hnm : nm' ∈ names (toHostLog l) :=
    TcpLayerTopHandshakeHostLog.mem_names_of_awaitsAt_some haw
  have hheld : aw' ∈ (held cs (toHostLog l)).listening := by
    simp only [held, List.mem_flatMap]
    exact ⟨nm', hnm, h⟩
  exact (TcpLayerTopHandshakeArriveDispatch.mem_held_listening_iff hR hRows aw').mp hheld

end TcpLayerTopHandshakeSynRecvListenRules
