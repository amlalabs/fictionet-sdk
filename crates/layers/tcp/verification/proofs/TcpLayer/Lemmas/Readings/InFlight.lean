import RfcFormTcpUniqPlaces
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.ReadingPathLimit

/-! # Whether an ICMP error quotes a segment in flight

Every reading of the log says the same (`seqInFlight_same`), and the host finds that too (`seqInFlight_iff`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs ds : Nat → List (Inc Msg)}
  {i : Usize} {row : conn.Conn Bf Rn} {inc d : Inc Msg}

theorem seqInFlight_protoRel {a₁ a₂ : Agreed} {p₁ p₂ : List Event} (rel : Uniq.ProtoRel p₁ p₂)
    (e : IcmpError Msg) : e.seqInFlight a₁ p₁ = e.seqInFlight a₂ p₂ := by
  obtain ⟨iss, una, nxt, -⟩ := Uniq.sndState_core_eq a₁ a₂ rel
  unfold IcmpError.seqInFlight
  dsimp only
  rw [iss, una, nxt]

private theorem not_in_flight {a : Agreed} {p : List Event} (none_ : ourSyns p = []) (e : IcmpError Msg) :
    e.seqInFlight a p = false := by
  unfold IcmpError.seqInFlight
  simp [SendStream.iss_none_of_ourSyns_nil p none_]

/-- A quoted sequence number of an open connection is in flight in every reading or in none. -/
theorem seqInFlight_same
    (own : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l)
      ds (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (last : (ds (slotRecordId i row)).getLast? = some d) (live : ended d.proto = false) (e : IcmpError Msg) :
    e.seqInFlight d.agreed d.proto = e.seqInFlight inc.agreed inc.proto := by
  obtain ⟨_, _, lastInc, matched⟩ := active
  have named := matched.in_names
  have first := own.1 _ named
  have second := reads.1 _ named
  by_cases busy : inc.proto = []
  · rw [busy, not_in_flight (a := inc.agreed) (p := []) rfl]
    refine not_in_flight (by_contra fun some_ => ?_) e
    have fresh : Uniq.pevs d ≠ [] := by
      intro none_
      rw [Uniq.proto_eq_carried_append_pevs, none_, List.append_nil] at some_
      exact some_ (Uniq.no_own_syn_carried second (List.mem_of_getLast? last))
    obtain ⟨c, member, rel⟩ := Uniq.recReads_proto_back first second (rows.reopen_no_syn_data _ named)
      (rows.listen_start_clean _ named) (List.mem_of_getLast? last) fresh
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
    have same := Uniq.getLast_of_live first.2.1 at_ ((Uniq.ended_protoRel rel).trans live)
    obtain rfl := Option.some.inj (same.symm.trans lastInc)
    refine some_ ?_
    rw [show d.proto = [] from List.eq_nil_of_length_eq_zero (by rw [← rel.length, busy]; rfl)]
    rfl
  · obtain ⟨d', last', rel⟩ := TcpLayerSizeRefusal.last_protoRel first second
      (rows.reopen_no_syn_data _ named) (rows.listen_start_clean _ named) lastInc matched.not_ended busy
    obtain rfl := Option.some.inj (last'.symm.trans last)
    exact (seqInFlight_protoRel rel e).symm

/-- The host's check of the quoted sequence number is RFC 5927's (4.1). -/
theorem seqInFlight_iff (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (four : HasFourTuple row.state)
    {e : IcmpError Msg} {number : U32} {pos : U64} (sequence : e.quotedSeq = some (UInt32.ofNat number.val))
    (lift : seq.lift_seq row.send.una number = ok pos) :
    e.seqInFlight inc.agreed inc.proto = true ↔ row.send.una ≤ pos ∧ pos < row.send.max := by
  obtain ⟨slot, _, _, matched⟩ := active
  have sound := (rows.slot_wf i row slot).connected four
  have low := sound.iss_le_una
  have next := sound.una_le_next
  have high := sound.next_le_max
  have limit := sound.max_lt_limit
  have span := span_of_room sound.send_room
  have cap : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have small : row.send.una.val < 2 ^ 62 := by omega
  by_cases sent : row.send.iss.val < row.send.max.val
  · obtain ⟨iss, una, nxt, -⟩ := matched.snd_sync four sent
    constructor
    · intro flight
      by_contra outside
      rw [TcpLayerTopHandshakeIcmpSpecs.seqInFlight_eq_false_of_outside_lift una nxt sequence small
        (by omega) span lift (by
          rcases Nat.lt_or_ge pos.val row.send.una.val with below | above
          · exact .inl below
          · exact .inr (Nat.le_of_not_lt fun under => outside ⟨above, under⟩))] at flight
      cases flight
    · rintro ⟨above, under⟩
      exact TcpLayerTopHandshakeIcmpSpecs.seqInFlight_of_lift_seq (by rw [iss]; rfl) una nxt sequence
        (by have := sound.iss_min; have cycle : seq.CYCLE.val = 4294967296 := seq.CYCLE_val; omega)
        small span lift above under
  · rw [not_in_flight (matched.unsent_syn_no_syns four (by omega)).1]
    refine ⟨nofun, fun ⟨above, under⟩ => ?_⟩
    have above' : row.send.una.val ≤ pos.val := above
    have under' : pos.val < row.send.max.val := under
    omega

end TcpLayerAcceptance
