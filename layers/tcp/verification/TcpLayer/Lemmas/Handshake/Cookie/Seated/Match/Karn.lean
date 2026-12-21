import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ctx
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers

/-!
# The seated row meets `RowMatchesInc.karn_sync`

`RowMatchesInc.karn_sync`, second clause: without Timestamps and with Karn's
timer off, every octet of a segment sent once and still outstanding was
followed by an RTT sample or a loss signal on the log (RFC 6298 §3), except
the <SYN> of a cookie incarnation's rebuilt <SYN,ACK> (the spec's own
exception, `RttPerRttOkWith cookie`, DEVIATIONS 5). A seated cookie
connection (RFC 4987 §3.6) has its Karn timer off (`accept_syn`), and the
only send on its log is the rebuilt <SYN,ACK>, a <SYN> of an incarnation with
rebuilt events. So the first clause is empty and the second exempts the one
send: `seat_karn_sync`.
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
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
  {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed}
  {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y start sent

/-- **The seated row meets `karn_sync`**: its Karn timer is off, and its one
send, the rebuilt <SYN,ACK>, is a <SYN> of an incarnation with rebuilt events. -/
theorem seat_karn_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .karn_sync := by
  dsimp only [SeatFld, Fld.holds]
  intro _
  have hk : (seatRow accepted ackOwed start sent eff).karn.active = false := h.acc.karn
  refine ⟨fun hact => (by rw [hk] at hact; cases hact), fun _ _ i s' n _ hget hck => ?_⟩
  exfalso
  have clean := h.op.clean.2.2.1
  rw [seatInc_entries] at hget
  have hreb : (seatInc inc p a r rm s sm).own.any Ev.isRebuilt = true := by
    show (inc.own ++ [Ev.rebuilt (Entry.received r rm), Ev.rebuilt (Entry.sent s sm)]).any
      Ev.isRebuilt = true
    simp [Ev.isRebuilt]
  by_cases hlt : i < (entries inc.log).length
  · rw [List.getElem?_append_left hlt] at hget
    have hok := clean _ (List.mem_of_getElem? hget)
    simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
  · rw [List.getElem?_append_right (by omega)] at hget
    have hj : i - (entries inc.log).length = 0 ∨ i - (entries inc.log).length = 1 ∨
        2 ≤ i - (entries inc.log).length := by omega
    rcases hj with e | e | e
    · rw [e] at hget; simp at hget
    · rw [e] at hget
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Entry.sent.injEq] at hget
      obtain ⟨rfl, -⟩ := hget
      have hsyn : s.seg.header.flags.syn = true := by rw [h.op.shape.s_flags]; rfl
      rw [hreb, hsyn] at hck
      simp at hck
    · rw [List.getElem?_eq_none (by simp; omega)] at hget; cases hget

#print axioms seat_karn_sync

end TcpLayerCookieSeatedPremises
