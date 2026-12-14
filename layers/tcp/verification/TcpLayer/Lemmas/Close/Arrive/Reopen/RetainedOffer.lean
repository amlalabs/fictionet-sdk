import TcpLayer.Lemmas.Close.Arrive.Reopen.TakeGeneralAcceptedHandoff
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Cookie.Tag

/-! # The offer a retained TIME-WAIT SYN is judged with

`Tcp.time_wait_handoff` reads the Timestamps offer for a SYN on a TIME-WAIT row
from the listener its listener-only scan finds, and from the row itself when the
scan finds none. The host log reads the same listener: the first matching
listener of the record histories (`firstMatchingListener`) and its offer
(`tsForNewAt`).
-/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveHandoff

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M B E R O : Type} {mem : memory.Memory M B E R O}

/-- A listener-only scan that finds no row leaves the host log without a
matching listener for the same addresses and ports. -/
theorem firstMatchingListener_none_of_find
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M B E R O} {log : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {source destination : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs log)
    (netRead : network_of source destination = ok (some net))
    (find : Tcp.find_for_with true mem host net sp dp = ok none) :
    firstMatchingListener cs (toHostLog log)
      ⟨⟨tcpToAddr destination, UInt16.ofNat dp.val⟩, ⟨tcpToAddr source, UInt16.ofNat sp.val⟩⟩ = none := by
  let pair : Lookup.Pair AddressesRoutes.Address :=
    ⟨⟨tcpToAddr destination, UInt16.ofNat dp.val⟩, ⟨tcpToAddr source, UInt16.ofNat sp.val⟩⟩
  have matching (row : conn.Conn B E) :
      matches_peer row net sp dp = ok Match.Listener ↔ row.state = .Listen ∧
        (⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ :
          Lookup.Awaits AddressesRoutes.Address).takes pair := by
    obtain ⟨result, native, _, listener⟩ := TcpLayerTopHandshakeSpecs.matches_peer_spec row net sp dp
    rw [native, Result.ok.injEq, listener]
    exact TcpLayerTopHandshakeArriveDispatch.matchesPeerListen_iff_takes row source destination
      net sp dp netRead
  obtain ⟨count, counted, run⟩ := (TcpLayerFindFor.find_for_listener_effect host net sp dp _).mp find
  cases run with
  | hit _ _ _ found => exact nomatch found.2
  | none all =>
    cases chosen : firstMatchingListener cs (toHostLog log) pair with
    | none => rfl
    | some nm =>
      exfalso
      have member : nm ∈ matchingListeners cs (toHostLog log) pair := pickMin_mem _ nm chosen
      obtain ⟨_, accepts⟩ := List.mem_filter.mp member
      obtain ⟨binding, inRecord, accepts⟩ := List.any_eq_true.mp accepts
      obtain ⟨k, other, otherSlot, _, stateOther, bindingEq⟩ :=
        TcpLayerTopHandshakeSynRecvListenRules.listening_row reads rows inRecord
      have otherMatches : matches_peer other net sp dp = ok Match.Listener :=
        (matching other).mpr ⟨stateOther, by rw [bindingEq]; exact of_decide_eq_true accepts⟩
      obtain ⟨total, totalRead, below, otherRead⟩ := otherSlot
      obtain rfl : total = count := Result.ok_injective (totalRead.symm.trans counted)
      rcases all k (Nat.zero_le _) below with connection | noMatch
      · have result := TcpLayerFindFor.answers_row otherRead connection
        rw [otherMatches] at result
        cases Result.ok_injective result
      · have result := TcpLayerFindFor.answers_row otherRead noMatch
        rw [otherMatches] at result
        cases Result.ok_injective result

/-- A SYN that stays with its TIME-WAIT row was judged with the offer of the
first matching listener of the host log, or with the row's own offer when the
log holds no matching listener. -/
theorem retained_offer_read
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M B E R O} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {donor : Usize} {previous : conn.Conn B E} {offers : Bool}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {seg : arrive.Seg} {mss : Option U16} {mtu : U32}
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (network : network_of src dst = ok (some net))
    (donorSlot : SlotSome mem host donor previous) (timeWait : previous.state = .TimeWait)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (retained : Tcp.time_wait_handoff mem host donor net sp dp seg mss mtu = ok (offers, none)) :
    offers = ((firstMatchingListener cs (toHostLog l)
        ⟨⟨tcpToAddr dst, UInt16.ofNat dp.val⟩, ⟨tcpToAddr src, UInt16.ofNat sp.val⟩⟩).map
      (tsForNewAt cs (toHostLog l))).getD previous.settings.offer_timestamps := by
  obtain ⟨_, _, _, donorRead⟩ := donorSlot
  have donorState : previous.incarnation.state = .TimeWait := timeWait
  rw [TcpEffect.time_wait_handoff_eq] at retained
  simp only [syn, ↓reduceIte, donorRead, bind_ok, donorState] at retained
  obtain ⟨selected, lookup, branch⟩ := Library.bind_ok_inv retained
  cases selected with
  | none =>
    rw [firstMatchingListener_none_of_find reads rows network lookup]
    exact ((Prod.mk.inj (Result.ok_injective branch)).1).symm
  | some listener =>
    obtain ⟨next, slot, listening, _, first⟩ :=
      TcpLayerTopHandshakeSynRecvListenRules.firstMatchingListener_of_find reads rows network lookup
    have listenerOffer := TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback
      listener next slot listening reads rows (fun _ matched => matched.settings_reads.1)
    obtain ⟨_, _, _, nextRead⟩ := slot
    obtain ⟨read, readRun, branch⟩ := Library.bind_ok_inv branch
    obtain rfl : read = some next := Result.ok_injective (readRun.symm.trans nextRead)
    obtain ⟨fresh, _, branch⟩ := Library.bind_ok_inv branch
    have offer : next.settings.offer_timestamps = offers := by
      cases fresh with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at branch
        exact (Prod.mk.inj (Result.ok_injective branch)).1
      | true =>
        simp only [↓reduceIte] at branch
        obtain ⟨blocked, _, branch⟩ := Library.bind_ok_inv branch
        cases blocked with
        | true =>
          simp only [↓reduceIte] at branch
          exact (Prod.mk.inj (Result.ok_injective branch)).1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at branch
          exact nomatch (Prod.mk.inj (Result.ok_injective branch)).2
    rw [first, Option.map_some, Option.getD_some, ← offer]
    exact listenerOffer

#print axioms firstMatchingListener_none_of_find
#print axioms retained_offer_read

end TcpLayerTopCloseArriveHandoff
