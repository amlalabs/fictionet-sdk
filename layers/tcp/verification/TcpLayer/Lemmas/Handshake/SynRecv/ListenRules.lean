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
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSpecs (MatchesPeerListen)

/-! ## Peer-match ↔ `Lookup` socket-pair / listener alignment -/

theorem matchesPeerListen_iff_takes {B E : Type} (row : conn.Conn B E)
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (hnet_of : network_of srcA dstA = ok (some net)) :
    MatchesPeerListen row net dp ↔
      row.state = .Listen ∧
      (⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ :
        Lookup.Awaits AddressesRoutes.Address).takes
        ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩ := by
  unfold MatchesPeerListen Lookup.Awaits.takes
  cases srcA with
  | V4 a =>
    cases dstA with
    | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V4 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hst, hlp, hbd⟩
        refine ⟨hst, by rw [hlp], ?_, fun _ h => by cases h⟩
        intro addr ha
        cases hrb : row.bound with
        | Any => rw [hrb] at ha; cases ha
        | V4 x =>
          rw [hrb] at ha hbd; subst hbd
          simp only [boundToAddr, Option.some.injEq] at ha; rw [← ha]; rfl
        | V6 _ => rw [hrb] at hbd; exact False.elim hbd
      · rintro ⟨hst, hlp, ha, -⟩
        refine ⟨hst, (TcpLayerDispatch.u16_ofNat_inj _ _).mp hlp, ?_⟩
        cases hrb : row.bound with
        | Any => trivial
        | V4 x =>
          have h1 := ha (.v4 x.bv) (by simp [boundToAddr, hrb])
          exact (TcpLayerDispatch.bv32_inj _ _).mp (AddressesRoutes.Address.v4.inj h1)
        | V6 x =>
          have h1 := ha (.v6 x.bv) (by simp [boundToAddr, hrb])
          simp [tcpToAddr] at h1
  | V6 a =>
    cases dstA with
    | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V6 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      constructor
      · rintro ⟨hst, hlp, hbd⟩
        refine ⟨hst, by rw [hlp], ?_, fun _ h => by cases h⟩
        intro addr ha
        cases hrb : row.bound with
        | Any => rw [hrb] at ha; cases ha
        | V4 _ => rw [hrb] at hbd; exact False.elim hbd
        | V6 x =>
          rw [hrb] at ha hbd; subst hbd
          simp only [boundToAddr, Option.some.injEq] at ha; rw [← ha]; rfl
      · rintro ⟨hst, hlp, ha, -⟩
        refine ⟨hst, (TcpLayerDispatch.u16_ofNat_inj _ _).mp hlp, ?_⟩
        cases hrb : row.bound with
        | Any => trivial
        | V4 x =>
          have h1 := ha (.v4 x.bv) (by simp [boundToAddr, hrb])
          simp [tcpToAddr] at h1
        | V6 x =>
          have h1 := ha (.v6 x.bv) (by simp [boundToAddr, hrb])
          exact (TcpLayerDispatch.bv128_inj _ _).mp (AddressesRoutes.Address.v6.inj h1)

end TcpLayerTopHandshakeArriveDispatch

namespace TcpLayerTopHandshakeSynRecvListenRules

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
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

/-- Native listener-only selection and the host's choice of a listening record
agree for the same addresses and decoded ports. -/
theorem firstMatchingListener_of_find {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {source destination : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {i : Usize}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs log)
    (netRead : network_of source destination = ok (some net))
    (find : Tcp.find_for_with true mem host net sp dp = ok (some i)) :
    let pair : Lookup.Pair AddressesRoutes.Address :=
      ⟨⟨tcpToAddr destination, UInt16.ofNat dp.val⟩, ⟨tcpToAddr source, UInt16.ofNat sp.val⟩⟩
    ∃ row, SlotSome mem host i row ∧ row.state = .Listen ∧
      (⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ :
        Lookup.Awaits AddressesRoutes.Address).takes pair ∧
      firstMatchingListener cs (toHostLog log) pair = some (slotRecordId i row) := by
  let pair : Lookup.Pair AddressesRoutes.Address :=
    ⟨⟨tcpToAddr destination, UInt16.ofNat dp.val⟩, ⟨tcpToAddr source, UInt16.ofNat sp.val⟩⟩
  have matching (row : conn.Conn Bf Rn) :
      matches_peer row net sp dp = ok Match.Listener ↔ row.state = .Listen ∧
        (⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ :
          Lookup.Awaits AddressesRoutes.Address).takes pair := by
    obtain ⟨result, native, _, listener⟩ := TcpLayerTopHandshakeSpecs.matches_peer_spec row net sp dp
    rw [native, Result.ok.injEq, listener]
    exact TcpLayerTopHandshakeArriveDispatch.matchesPeerListen_iff_takes row source destination
      net sp dp netRead
  obtain ⟨count, counted, run⟩ := (TcpLayerFindFor.find_for_listener_effect host net sp dp _).mp find
  -- The record of a slot that matches is one bound to an address exactly when its row is.
  have boundRecord {k : Usize} {other : conn.Conn Bf Rn} (slot : SlotSome mem host k other)
      (state : other.state = .Listen)
      (takes : (⟨boundToAddr other.bound, UInt16.ofNat other.ends.local_port.val, none⟩ :
        Lookup.Awaits AddressesRoutes.Address).takes pair)
      (member : slotRecordId k other ∈ matchingListeners cs (toHostLog log) pair) :
      slotRecordId k other ∈ boundListeners cs (toHostLog log) pair ↔
        ¬ TcpLayerFindFor.Unbound mem host.rows k := by
    have records := TcpLayerTopHandshakeArriveDispatch.recordAt_listen reads rows slot state
    obtain ⟨_, _, _, read⟩ := slot
    have unbound : TcpLayerFindFor.Unbound mem host.rows k ↔ other.bound = .Any := by
      refine ⟨fun ⟨row, read', any⟩ => ?_, fun any => ⟨other, read, any⟩⟩
      rw [read] at read'
      obtain rfl := Option.some.inj (Result.ok_injective read')
      exact any
    rw [unbound]
    unfold boundListeners
    rw [List.mem_filter, records]
    simp only [member, true_and, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq, takes]
    cases other.bound <;> simp [boundToAddr]
  cases run with
  | connection _ impossible _ => exact impossible.elim
  | @listener j below answer _ first =>
    rcases answer with ⟨_, impossible⟩ | ⟨row, native, readMatch⟩
    · cases impossible
    · obtain ⟨state, takes⟩ := (matching row).mp readMatch
      have slot : SlotSome mem host i row := ⟨count, counted, below, native⟩
      obtain ⟨_, _, _, matched, _⟩ := (rows.slot_wf i row slot).listener state
      have records := TcpLayerTopHandshakeArriveDispatch.recordAt_listen reads rows slot state
      have member : slotRecordId i row ∈ matchingListeners cs (toHostLog log) pair := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_eraseDups.mpr matched.in_names, ?_⟩
        rw [records]
        simpa only [List.any_cons, List.any_nil, Bool.or_false] using decide_eq_true takes
      refine ⟨row, slot, state, takes, ?_⟩
      apply firstMatchingListener_eq_some member
      intro nm member' other'
      obtain ⟨_, accepts⟩ := List.mem_filter.mp member'
      obtain ⟨binding, inRecord, accepts⟩ := List.any_eq_true.mp accepts
      obtain ⟨k, other, otherSlot, recordName, stateOther, bindingEq⟩ :=
        listening_row reads rows inRecord
      have takesOther : (⟨boundToAddr other.bound, UInt16.ofNat other.ends.local_port.val, none⟩ :
          Lookup.Awaits AddressesRoutes.Address).takes pair := by
        rw [bindingEq]; exact of_decide_eq_true accepts
      have otherMatches := (matching other).mpr ⟨stateOther, takesOther⟩
      obtain ⟨total, totalRead, belowOther, otherRead⟩ := id otherSlot
      obtain rfl : total = count := Result.ok_injective (totalRead.symm.trans counted)
      have apart : k ≠ i := by
        rintro rfl
        rw [native] at otherRead
        obtain rfl := Option.some.inj (Result.ok_injective otherRead)
        exact other' recordName.symm
      subst recordName
      have mine := boundRecord slot state takes member
      have theirs := boundRecord otherSlot stateOther takesOther member'
      rcases first k belowOther (.inr ⟨other, otherRead, otherMatches⟩) apart with
        ⟨isBound, any⟩ | ⟨alike, lower⟩
      · exact .inl ⟨mine.mpr isBound, fun h => theirs.mp h any⟩
      · exact .inr ⟨by rw [mine, theirs, alike], Nat.le_of_lt (tcpNameId_lt_of_row_lt lower)⟩

end TcpLayerTopHandshakeSynRecvListenRules
