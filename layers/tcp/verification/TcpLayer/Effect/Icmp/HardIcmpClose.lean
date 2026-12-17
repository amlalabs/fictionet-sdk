import Library
import FictionetLayerTcp
import ReceiveBufferProofs
import TcpLayer.Effect.Arrive.ReturnsToListen

/-! # `Conn::hard_icmp_close`, the one place proofs read it

`hard_icmp_close` ends SYN-SENT or SYN-RECEIVED on a hard ICMP error (RFC
1122 section 4.2.3.9). A row that `returns_to_listen` (opened passively, the
user has not called CLOSE) goes back to LISTEN (`passive_back_to_listen`); any
other row is closed (`close_row`) as refused (`refusedRow`), with its send and
early buffers cleared; the octets received in order stay for RECEIVE. Either way the cold mask is refreshed.

`hard_icmp_close_effect` states a run as `HardIcmpCloseRun`. It is the only
proof that unfolds `icmp.Conn.hard_icmp_close`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerHardIcmpClose

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row recording that its connection was refused, before it is closed. -/
def refusedRow (row : conn.Conn B E) : conn.Conn B E :=
  { row with incarnation := { row.incarnation with ended := some .ConnectionRefused } }

/-- What a run of `hard_icmp_close` does. -/
inductive HardIcmpCloseRun (row : conn.Conn B E) : conn.Conn B E → Prop
  /-- A passive row the user has not closed: back to LISTEN. -/
  | listen {l r : conn.Conn B E}
      (back : arrive.Conn.returns_to_listen iR iM eR eM row = ok true)
      (listen : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok l)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM l = ok r) :
      HardIcmpCloseRun row r
  /-- Any other row: closed, its send and early buffers cleared. -/
  | close {c r : conn.Conn B E} {sb : ring.Ring B} {ea : assemble.Runs E}
      (stays : arrive.Conn.returns_to_listen iR iM eR eM row = ok false)
      (closeRow : arrive.Conn.close_row iR iM eR eM (refusedRow row) = ok c)
      (sendClear : ring.Ring.clear iR iM c.send_buffer = ok sb)
      (earlyClear : assemble.Runs.clear eR eM c.early = ok ea)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
        { c with send_buffer := sb, early := ea } = ok r) :
      HardIcmpCloseRun row r

theorem hard_icmp_close_to_run {row r : conn.Conn B E}
    (h : icmp.Conn.hard_icmp_close iR iM eR eM row = ok r) :
    HardIcmpCloseRun iR iM eR eM row r := by
  unfold icmp.Conn.hard_icmp_close at h
  obtain ⟨back, hback, hrest⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨r1, hr1, hrefresh⟩ := ReceiveBufferProofs.bind_ok_inv hrest
  cases back with
  | true =>
    simp only [↓reduceIte] at hr1
    exact .listen hback hr1 hrefresh
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hr1
    obtain ⟨c, hc, h1⟩ := ReceiveBufferProofs.bind_ok_inv hr1
    obtain ⟨sb, hsb, h2⟩ := ReceiveBufferProofs.bind_ok_inv h1
    obtain ⟨ea, hea, h4⟩ := ReceiveBufferProofs.bind_ok_inv h2
    obtain rfl := (Result.ok_injective h4).symm
    exact .close hback hc hsb hea hrefresh

theorem hard_icmp_close_of_run {row r : conn.Conn B E} (run : HardIcmpCloseRun iR iM eR eM row r) :
    icmp.Conn.hard_icmp_close iR iM eR eM row = ok r := by
  unfold icmp.Conn.hard_icmp_close
  cases run with
  | listen back listen refresh =>
    refine Library.bind_eq_ok.mpr ⟨_, back, ?_⟩
    simp only [↓reduceIte]
    exact Library.bind_eq_ok.mpr ⟨_, listen, refresh⟩
  | close stays closeRow sendClear earlyClear refresh =>
    refine Library.bind_eq_ok.mpr ⟨_, stays, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, ?_, refresh⟩
    refine Library.bind_eq_ok.mpr ⟨_, closeRow, ?_⟩
    simp only [sendClear, earlyClear, bind_ok]

theorem hard_icmp_close_effect (row r : conn.Conn B E) :
    icmp.Conn.hard_icmp_close iR iM eR eM row = ok r ↔ HardIcmpCloseRun iR iM eR eM row r :=
  ⟨hard_icmp_close_to_run iR iM eR eM, hard_icmp_close_of_run iR iM eR eM⟩

end TcpLayerHardIcmpClose
