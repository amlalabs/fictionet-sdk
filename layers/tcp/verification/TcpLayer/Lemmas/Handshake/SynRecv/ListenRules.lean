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
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Effect.Tcp.FindFor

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

/-- The listening entry comes from the live slot of this particular record. -/
theorem listening_row {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    {nm : Nat} {aw : Lookup.Awaits AddressesRoutes.Address}
    (h : aw ∈ (recordAt cs (toHostLog l) nm).listening) :
    ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.state = .Listen ∧
      (⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ :
        Lookup.Awaits AddressesRoutes.Address) = aw := by
  have read := TcpLayerTopHandshakeHostLog.mem_names_of_awaitsAt_some
    (stateOf_listening_some _ _ _ _ h)
  rcases TcpLayerTopHandshakeArriveDispatch.recordAt_of_mem_names hR hRows read with
    empty | ⟨i, row, slot, recordName, state, listening⟩ | ⟨_, _, _, _, _, connected⟩
  · rw [empty] at h; cases h
  · rw [listening] at h
    exact ⟨i, row, slot, recordName, state, (List.mem_singleton.mp h).symm⟩
  · rw [connected] at h; cases h

/-- Native listener-only selection and the host's minimum record name agree.
The address conversion supplies the same matching predicate on each side. -/
theorem firstMatchingListener_of_find {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {i : Usize}
    {pair : Lookup.Pair AddressesRoutes.Address}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs)
    (rows : RowsInv mem laws config key host cs log)
    (addresses : ∀ row : conn.Conn Bf Rn, TcpLayerTopHandshakeSpecs.MatchesPeerListen row net dp ↔
      row.state = .Listen ∧
      (⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ :
        Lookup.Awaits AddressesRoutes.Address).takes pair)
    (find : Tcp.find_for_with true mem host net sp dp = ok (some i)) :
    ∃ row, SlotSome mem host i row ∧ row.state = .Listen ∧
      firstMatchingListener cs (toHostLog log) pair = some (slotRecordId i row) := by
  have matching (row : conn.Conn Bf Rn) :
      matches_peer row net sp dp = ok Match.Listener ↔ row.state = .Listen ∧
        (⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ :
          Lookup.Awaits AddressesRoutes.Address).takes pair := by
    obtain ⟨result, native, _, listener⟩ := TcpLayerTopHandshakeSpecs.matches_peer_spec row net sp dp
    rw [native, Result.ok.injEq, listener]
    exact addresses row
  obtain ⟨count, counted, run⟩ := (TcpLayerFindFor.find_for_listener_effect host net sp dp _).mp find
  cases run with
  | @hit j _ _ below before found =>
    obtain ⟨answer, index⟩ := found
    have sameIndex : i = j := Option.some.inj index
    subst i
    rcases answer with ⟨_, impossible⟩ | ⟨row, native, readMatch⟩
    · cases impossible
    · obtain ⟨state, takes⟩ := (matching row).mp readMatch
      have slot : SlotSome mem host j row := ⟨count, counted, below, native⟩
      obtain ⟨_, _, _, matched, _⟩ := (rows.slot_wf j row slot).listener state
      have records := TcpLayerTopHandshakeArriveDispatch.recordAt_listen reads rows slot state
      refine ⟨row, slot, state, ?_⟩
      unfold firstMatchingListener
      apply pickMin_eq_some
      · apply List.mem_filter.mpr
        refine ⟨List.mem_eraseDups.mpr matched.in_names, ?_⟩
        rw [records]
        simpa only [List.any_cons, List.any_nil, Bool.or_false] using decide_eq_true takes
      · intro nm member
        obtain ⟨_, accepts⟩ := List.mem_filter.mp member
        obtain ⟨binding, inRecord, accepts⟩ := List.any_eq_true.mp accepts
        obtain ⟨k, other, otherSlot, recordName, stateOther, bindingEq⟩ :=
          listening_row reads rows inRecord
        have otherMatches : matches_peer other net sp dp = ok Match.Listener :=
          (matching other).mpr ⟨stateOther, by rw [bindingEq]; exact of_decide_eq_true accepts⟩
        rcases Nat.lt_trichotomy k.val j.val with earlier | same | later
        · obtain ⟨_, _, _, otherRead⟩ := otherSlot
          rcases before k (Nat.zero_le _) earlier with connection | noMatch
          · have result := TcpLayerFindFor.answers_row otherRead connection
            rw [otherMatches] at result
            cases Result.ok_injective result
          · have result := TcpLayerFindFor.answers_row otherRead noMatch
            rw [otherMatches] at result
            cases Result.ok_injective result
        · have sameSlot : k = j := UScalar.eq_of_val_eq same
          subst k
          obtain ⟨_, _, _, otherRead⟩ := otherSlot
          rw [native] at otherRead
          obtain rfl := Option.some.inj (Result.ok_injective otherRead)
          rw [← recordName]
        · rw [← recordName]
          exact Nat.le_of_lt (tcpNameId_lt_of_row_lt later)

end TcpLayerTopHandshakeSynRecvListenRules
