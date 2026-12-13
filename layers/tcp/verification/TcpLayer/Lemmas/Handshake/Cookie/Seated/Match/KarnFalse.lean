import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ctx
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers

/-!
# The seated row fails `RowMatchesInc.karn_sync`

`RowMatchesInc.karn_sync`, second clause: without Timestamps and with Karn's
timer off, every octet of a segment sent once and still outstanding was
followed by an RTT sample or a loss signal on the log (RFC 6298 §3, the
row's half of `RttPerRttOk`). A seated cookie connection (RFC 4987 §3.6)
has its rebuilt <SYN,ACK> outstanding (SND.UNA = ISS < SND.MAX = ISS+1),
its Karn timer off (`accept_syn`; the <SYN,ACK>'s send time is not kept, the
spec's own exception: `RttPerRttOkWith cookie`, DEVIATIONS 5) and nothing
after the <SYN,ACK> on its log. So the clause fails for every seated row:
`seat_not_karn_sync`. The go lemmas of SYN-RECEIVED take the old row's
`RowMatchesInc` as a premise (`hm`), so they cannot be applied to the seated
row as typed.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss deviceMtu net tag localMss p a r rm s sm y start sent

/-- **The seated row fails `karn_sync`**: its rebuilt <SYN,ACK> is outstanding,
sent once, untimed, and followed by nothing on the log. -/
theorem seat_not_karn_sync (h : SEAT) :
    ¬ SeatFld deviceMtu laws l nm accepted ackOwed start sent inc p a r rm s sm .karn_sync := by
  intro hk
  dsimp only [SeatFld, Fld.holds] at hk
  have hft : HasFourTuple (seatRow accepted ackOwed start sent).state := by
    rw [h.state]; trivial
  have clean := h.op.clean.2.2.1
  have hlog : entries (seatInc inc p a r rm s sm).log =
      entries inc.log ++ [.received r rm, .sent s sm] := seatInc_entries inc p a r rm s sm
  have hget : (entries (seatInc inc p a r rm s sm).log)[(entries inc.log).length + 1]? =
      some (Entry.sent s sm) := by
    rw [hlog, List.getElem?_append_right (by omega)]
    simp
  have hlen : (entries (seatInc inc p a r rm s sm).log).length = (entries inc.log).length + 2 := by
    rw [hlog]; simp
  have htake : proj ((entries (seatInc inc p a r rm s sm).log).take ((entries inc.log).length + 1)) =
      [.received r] := by
    rw [hlog, show entries inc.log ++ [Entry.received r rm, Entry.sent s sm] =
        (entries inc.log ++ [Entry.received r rm]) ++ [Entry.sent s sm] by simp,
      show (entries inc.log).length + 1 = (entries inc.log ++ [Entry.received r rm]).length by simp,
      List.take_left, TcpLayerCookieTrace.proj_append']
    have h0 : proj (entries inc.log) = [] := h.op.clean.1
    rw [h0]; rfl
  obtain ⟨-, hk2⟩ := hk hft
  have hss : streamSend a (proj ((entries (seatInc inc p a r rm s sm).log).take
      ((entries inc.log).length + 1))) s.seg = true := by
    rw [htake]
    simp [streamSend, TcpLayerCookieTrace.s_rst h.op.shape, keepAliveForm,
      TcpLayerCookieTrace.sndState_r, SndState.init]
  have honce : sentOnce a (entries (seatInc inc p a r rm s sm).log) ((entries inc.log).length + 1) s := by
    intro j hj hne z m hz
    exfalso
    rw [hlog] at hz
    by_cases hlt : j < (entries inc.log).length
    · rw [List.getElem?_append_left hlt] at hz
      have hok := clean _ (List.mem_of_getElem? hz)
      simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
    · rw [List.getElem?_append_right (by omega)] at hz
      have hj' : j - (entries inc.log).length = 0 ∨ j - (entries inc.log).length = 1 ∨
          2 ≤ j - (entries inc.log).length := by omega
      rcases hj' with e | e | e
      · rw [e] at hz; simp at hz
      · exact hne (by omega)
      · rw [List.getElem?_eq_none (by simp; omega)] at hz; cases hz
  have hocc : occupies s.seg (UInt32.ofNat start.val) = true := by
    unfold occupies
    rw [h.iss_u32]
    rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq]
    unfold TcpProtoSpec.Before.inRange32
    have hsub0 : (s.seg.header.seq - s.seg.header.seq).toNat = 0 := by simp [UInt32.sub_self]
    rw [hsub0]
    have hlen1 : s.seg.segLen = 1 := by
      simp [Segment.segLen, h.op.shape.s_data, h.op.shape.s_flags, Cookie.synAckOnly]
    rw [hlen1]; decide
  have hres := hk2 (show accepted.agreed.stamps = .Off from h.acc.stamps)
    (show accepted.karn.active = false from h.acc.karn) ((entries inc.log).length + 1) s sm
    (by rw [hlen]; omega) hget hss honce start.val (show start.val ≤ start.val from le_refl _)
    (show start.val < sent.val by have := h.sentVal; omega) hocc
  rcases hres with ⟨k, t, rr, hik, hkl, -⟩ | ⟨k, e, hik, hkl, -⟩ <;> rw [hlen] at hkl <;> omega

end TcpLayerCookieSeatedPremises
