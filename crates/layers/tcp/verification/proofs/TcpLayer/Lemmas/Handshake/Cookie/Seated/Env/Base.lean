import TcpLayer.Lemmas.Handshake.Cookie.Seated.Accepted
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Opening

/-!
# The seated row's fields, read off the accepted row

`seatRow accepted ackOwed start sent now eff` (RFC 4987 §3.6, `open_cookie_listener`)
differs from the accepted row only in the ACK owed, the window edge (put at
RCV.NXT), the send sequence variables (ISS = SND.UNA = SND.WL2 = `start`,
SND.NXT = SND.MAX = `sent`), the recovery point (`start`) and the ISN mark
(seated). The `seatRow_*` lemmas name those reads, each by `rfl`.

* `Run.stampsOff`: the rebuilt <SYN> carries no Timestamps option, so the
  accepted row agrees none (RFC 7323 §3.2; `accept_syn_stamps`).
* `Seating.listenerPassive`: the listener in LISTEN was opened passively
  (its record's log is a LISTEN log, `RowMatchesInc.settings_sync`).
* `Accepted.seatConnected`: the seated row's `ConnectedRowWfWith`, from the
  accepted row's bounds (`AcceptedSynRowFacts.liveBounds`) and the seat.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

section Fields
variable {Bf Rn : Type} (a : conn.Conn Bf Rn) (o : Bool) (st se now : U64)

theorem seatRow_state : (seatRow a o st se now).state = a.state := rfl
theorem seatRow_send_iss : (seatRow a o st se now).send.iss = st := rfl
theorem seatRow_send_una : (seatRow a o st se now).send.una = st := rfl
theorem seatRow_send_next : (seatRow a o st se now).send.next = se := rfl
theorem seatRow_send_max : (seatRow a o st se now).send.max = se := rfl
theorem seatRow_send_fin : (seatRow a o st se now).send.fin = a.send.fin := rfl
theorem seatRow_send_buffer : (seatRow a o st se now).send_buffer = a.send_buffer := rfl
theorem seatRow_recv_buffer : (seatRow a o st se now).recv_buffer = a.recv_buffer := rfl
theorem seatRow_recv_next : (seatRow a o st se now).recv.next = a.recv.next := rfl
theorem seatRow_recv_edge : (seatRow a o st se now).recv.edge = a.recv.next := rfl
theorem seatRow_recv_irs : (seatRow a o st se now).recv.irs = a.recv.irs := rfl
theorem seatRow_early : (seatRow a o st se now).early = a.early := rfl
theorem seatRow_isn : (seatRow a o st se now).incarnation.isn = .Seated := rfl
theorem seatRow_textStart : textStart (seatRow a o st se now) = st.val + 1 := by
  unfold textStart; exact Nat.max_eq_right (Nat.le_succ _)

end Fields

variable {M Bf Rn Rw Ow : Type}

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {host : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64}

/-- The rebuilt <SYN> carries no Timestamps option: the accepted row agrees none. -/
theorem Run.stampsOff
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    accepted.agreed.stamps = .Off := by
  have stamps := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_stamps _ _ _ _ (bufLaw laws)
    { row with now := eff } accepted (some peerMss) none .No (TcpEffect.rebuiltSynSeg sg peerIsn) ends eff
    deviceMtu run.listening run.accept
  simp only [TcpEffect.rebuiltSynSeg, Option.isSome_none, Bool.and_false] at stamps
  cases h : accepted.agreed.stamps
  · rfl
  · rw [h] at stamps; cases stamps

end

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx}

/-- The listener in LISTEN was opened passively: its record's log is a LISTEN log. -/
theorem Seating.listenerPassive {config : RowPlaces}
    (op : Seating deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (listens : row.state = .Listen) : row.opened = .Passive := by
  have logListens := (op.matched.listen_sync listens).2.1
  unfold listening at logListens
  simp only [Bool.and_eq_true, beq_iff_eq] at logListens
  have passive : openedPassively (entries inc.log) = true := by
    unfold openedPassively
    exact beq_iff_eq.mpr logListens.1.1.1
  have native := op.matched.settings_sync.2.2.2.2.2.2.2.2.2
  rw [passive] at native
  cases mode : row.opened with
  | Active => rw [mode] at native; cases native
  | Passive => rfl

end

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {row accepted : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}

/-- The seated row's four-tuple bounds: the accepted row's, with the send
sequence variables at `start` and `sent` = `start` + 1 (`start` within one
cycle past `CYCLE`), nothing outstanding past the SYN, and the window edge at
RCV.NXT. -/
theorem Accepted.seatConnected {config : RowPlaces} (acc : Accepted laws config row accepted eff sg ends peerMss peerIsn deviceMtu)
    {ackOwed : Bool} {start sent now : U64} (lo : seq.CYCLE.val ≤ start.val)
    (hi : start.val < seq.CYCLE.val + seq.CYCLE.val) (hsent : sent.val = start.val + 1)
    {matched : Prop} (hmatched : matched) :
    ConnectedRowWfWith laws matched (seatRow accepted ackOwed start sent now) := by
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29⟩ := acc.facts.liveBounds
  have hfin := acc.fin
  have hlen := acc.sendLen
  have hlenv : accepted.send_buffer.len.val = 0 := by rw [hlen]; rfl
  have cong : CongestionWf accepted.congestion accepted.cc.cubic := a26
  unfold CongestionWf at cong
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, a7, a8, a9, a10, a11, a12, ?_, ?_, ?_, ?_, a17, a18,
    a19, a20, a21, a22, a23, a24, a25, ?_, ?_, ?_, a29, hmatched⟩
  · show seq.CYCLE.val ≤ start.val; exact lo
  · show start.val ≤ start.val; exact Nat.le_refl _
  · show start.val ≤ sent.val; omega
  · show sent.val ≤ sent.val; exact Nat.le_refl _
  · show sent.val < seq.LIMIT.val; omega
  · show sent.val - start.val + finRoom accepted.send.fin ≤ 1073741826
    rw [hfin]; simp only [finRoom]; omega
  · unfold sendEnd isnRoom
    rw [seatRow_textStart, seatRow_send_buffer, seatRow_send_fin, hfin, seatRow_isn, hlenv]
    dsimp only
    omega
  · show accepted.recv.next.val ≤ accepted.recv.next.val; exact Nat.le_refl _
  · show accepted.recv.next.val - accepted.recv.next.val ≤ 1073741824; omega
  · show accepted.recv.next.val - accepted.recv.next.val ≤
      65535 * 2 ^ accepted.agreed.receive_shift.val
    rw [Nat.sub_self]; exact Nat.zero_le _
  · show accepted.recv.next.val < seq.LIMIT.val - 1; omega
  · unfold CongestionWf
    exact ⟨cong.1, show seq.CYCLE.val ≤ start.val from lo, show start.val < seq.LIMIT.val by omega⟩
  · intro at' sentFin
    rw [seatRow_send_fin, hfin] at sentFin; cases sentFin
  · show accepted.recv.next.val - accepted.recv.next.val ≤ _
    rw [Nat.sub_self]; exact Nat.zero_le _

end

end TcpLayerCookieSeatedPremises
