import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Lemmas.Cookie.SlotCongr
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Effect.Cookie.SentAt

/-!
# The confirm hook on hosts with the same rows, at any key

`open_cookie_listener` reads the host's cookie key and last cookie time, the
row at the slot and nothing else of the host, and writes only that slot. On
two hosts that agree on all of these (`TcpRowsEquiv`), it ends on hosts that
again agree: the same quiet answer, or the same connection seated in the slot
(RFC 4987 §3.6).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv)

set_option autoImplicit false

namespace TcpLayerCookieCongr

variable {M Bf Rn Rw Ow : Type}

/-- A run of the confirm hook on `b` is one on any `a` with the same rows,
and the two hosts it leaves have the same rows. -/
theorem open_cookie_listener_of_rowsEquiv {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {a b b' : Tcp M Bf Rn Rw Ow} (hobs : TcpRowsEquiv mem a b)
    {at_ : Usize} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {now : U64}
    {mtu : U32}
    (run : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem b at_ network decoded sg syns now mtu = ok b') :
    ∃ a', fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem a at_ network decoded sg syns now mtu = ok a' ∧
      TcpRowsEquiv mem a' b' := by
  have cookies : a.cookies = b.cookies := hobs.cookies
  have sentAt : a.cookieSentAt = b.cookieSentAt := hobs.cookieSentAt
  have cm : TcpEffect.confirmMtu a mtu = TcpEffect.confirmMtu b mtu := by
    unfold TcpEffect.confirmMtu; rw [hobs.cookie_ack_mtu]
  have sameRow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows j := hobs.row
  have quietA : TcpEffect.OpenCookieListenerRun mem a at_ network decoded sg syns now mtu a →
      ∃ a', fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem a at_ network decoded sg syns now mtu = ok a' ∧
        TcpRowsEquiv mem a' b := fun r => ⟨a, TcpEffect.open_cookie_listener_of_run mem r, hobs⟩
  cases TcpEffect.open_cookie_listener_to_run mem run with
  | noKey key => exact quietA (.noKey (cookies.trans key))
  | flags key bits => exact quietA (.flags (cookies.trans key) bits)
  | noRow key bits slot => exact quietA (.noRow (cookies.trans key) bits ((sameRow at_).trans slot))
  | notListen key bits slot state =>
    exact quietA (.notListen (cookies.trans key) bits ((sameRow at_).trans slot) state)
  | noCookie key bits slot state readEnds cookie =>
    exact quietA (.noCookie (cookies.trans key) bits ((sameRow at_).trans slot) state readEnds
      (cookie_of_congr cookies sentAt cookie))
  | noRoute key bits slot state readEnds cookie route =>
    exact quietA (.noRoute (cookies.trans key) bits ((sameRow at_).trans slot) state readEnds
      (cookie_of_congr cookies sentAt cookie) (cm ▸ route))
  | synIgnored key bits slot state readEnds cookie route ignored =>
    exact quietA (.synIgnored (cookies.trans key) bits ((sameRow at_).trans slot) state readEnds
      (cookie_of_congr cookies sentAt cookie) (cm ▸ route) ignored)
  | vacant key bits slot state readEnds cookie route admitted slotMut =>
    exfalso
    obtain ⟨o, back, read, write⟩ := laws.rows.1 b.rows at_
    rw [slot] at read
    obtain rfl := TcpLayerScoreboard.ok_inj read
    rw [slotMut] at write
    cases (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1
  | @seated codec row listener accepted seatedRow ends peerMss peerIsn back free sent key bits slot state
      readEnds cookie route admitted slotMut acceptSyn room seatIss synAckEnd =>
    obtain ⟨o, backB, readB, writeB⟩ := laws.rows.1 b.rows at_
    rw [slot] at readB
    obtain rfl := TcpLayerScoreboard.ok_inj readB
    rw [slotMut] at writeB
    obtain ⟨sameListener, sameBack⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj writeB)
    obtain rfl := Option.some.inj sameListener
    obtain ⟨oA, backA, readA, writeA⟩ := laws.rows.1 a.rows at_
    rw [(sameRow at_).trans slot] at readA
    obtain rfl := TcpLayerScoreboard.ok_inj readA
    let written := TcpEffect.cookieSynAckSent seatedRow sent now
    obtain ⟨countA, rowsA⟩ := laws.rows.2.1 a.rows at_ listener backA writeA written
    obtain ⟨countB, rowsB⟩ := laws.rows.2.1 b.rows at_ listener back slotMut written
    refine ⟨{ a with rows := backA (some written) },
      TcpEffect.open_cookie_listener_of_run mem (.seated (cookies.trans key) bits
        ((sameRow at_).trans slot) state readEnds (cookie_of_congr cookies sentAt cookie) (cm ▸ route)
        admitted writeA (cm ▸ acceptSyn) room seatIss synAckEnd),
      TcpLayerTopHandshakeSynRecvDue.tcpRowsEquiv_with_rows hobs
        (countA.trans (hobs.count.trans countB.symm)) fun j => ?_⟩
    rw [rowsA j, rowsB j]
    by_cases same : j = at_
    · simp [same]
    · simp only [same, ↓reduceIte]
      exact sameRow j

end TcpLayerCookieCongr
