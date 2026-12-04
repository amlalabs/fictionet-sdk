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
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Scoreboard

/-! # A passive SYN-RECEIVED row's return to LISTEN and the host's listener rules

v2.2's `HostRules` keep at most one record listening on an overlapping bound
of a port (`awaitsOverlap`), and decide whether a passive SYN-RECEIVED log
that ends with `toListen` returns to LISTEN or closes (`ToListenOk`: closes
exactly when another record listens on an overlapping bound). The Rust
decides the same with `Tcp.settle_listen` over the rows. These lemmas read
the host rule's side off the rows:

* `stateOf_listening_some`: a listening entry of a record is the binding its
  latest passive OPEN awaits;
* `listening_row`: every listening entry of a record is a LISTEN row's;
* `no_overlap_of_rows`: with no LISTEN row conflicting with the SYN-RECEIVED
  row (`settle_listen`'s keep branch), no record's listening entry overlaps
  the row's binding, in either order;
* `not_blocked_of_rows`: then `otherListenerAt` does not hold for it.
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

/-- Every listening entry of a record is the binding of a LISTEN row. -/
theorem listening_row {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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

/-- With no LISTEN row conflicting with the SYN-RECEIVED row at `at_`, no
record listens on a binding that overlaps the row's, in either order. -/
theorem no_overlap_of_rows {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row) (hst : row.state = .SynReceived)
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false)
    {nm' : Nat} {aw' : Lookup.Awaits AddressesRoutes.Address}
    (h : aw' ∈ (recordAt cs (toHostLog l) nm').listening) :
    let aw : Lookup.Awaits AddressesRoutes.Address :=
      ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
    awaitsOverlap aw aw' = false ∧ awaitsOverlap aw' aw = false := by
  intro aw
  obtain ⟨j, r2, hs2, hl2, rfl⟩ := listening_row hR hRows h
  have hj : j ≠ at_ := by
    intro hj
    subst hj
    obtain ⟨n1, hn1, -, hr1⟩ := hslot
    obtain ⟨n2, hn2, -, hr2⟩ := hs2
    rw [hr1] at hr2
    have : row = r2 := by
      have := TcpLayerArrive.ok_inj hr2
      exact Option.some.inj this
    subst this
    rw [hst] at hl2; cases hl2
  constructor
  · cases hov : awaitsOverlap aw ⟨boundToAddr r2.bound, UInt16.ofNat r2.ends.local_port.val, none⟩ with
    | false => rfl
    | true =>
      obtain ⟨hp, hb⟩ := TcpLayerTopHandshakeSynRecvSettle.awaitsOverlap_rows _ _ _ _ hov
      rw [(hlisten j r2 hj hs2 hl2 hp).1] at hb
      exact (Bool.false_ne_true (TcpLayerArrive.ok_inj hb)).elim
  · cases hov : awaitsOverlap ⟨boundToAddr r2.bound, UInt16.ofNat r2.ends.local_port.val, none⟩ aw with
    | false => rfl
    | true =>
      obtain ⟨hp, hb⟩ := TcpLayerTopHandshakeSynRecvSettle.awaitsOverlap_rows _ _ _ _ hov
      rw [(hlisten j r2 hj hs2 hl2 hp.symm).2] at hb
      exact (Bool.false_ne_true (TcpLayerArrive.ok_inj hb)).elim

/-- With no LISTEN row conflicting with the SYN-RECEIVED row, no other record
listens on an overlapping binding (`otherListenerAt` fails). -/
theorem not_blocked_of_rows {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {nm : Nat}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ row) (hst : row.state = .SynReceived)
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false)
    (haw : awaitsAt nm (toHostLog l) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩) :
    ¬ ∃ aw, awaitsAt nm (toHostLog l) = some aw ∧ otherListenerAt cs (toHostLog l) nm aw := by
  rintro ⟨aw, haw', nm', -, -, aw', hmem', hov⟩
  rw [haw] at haw'
  cases haw'
  rw [(no_overlap_of_rows hR hRows hslot hst hlisten hmem').2] at hov
  cases hov

end TcpLayerTopHandshakeSynRecvListenRules
