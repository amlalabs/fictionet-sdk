import TcpLayer.Inv.TopInv.OfFrame

/-! # Send ends and ISN room: where a row's send sequence space ends -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

/-- The octet our FIN still takes past SND.MAX: 1 until the FIN has gone (`Fin::Sent`), then 0.
`RowsInv.slot_wf` keeps SND.MAX - SND.UNA plus it within 2^30 + 2, so the FIN sent last at
SND.MAX still ends within 2^30 + 2 of SND.UNA. -/
def finRoom : conn.Fin → Nat
  | .Sent _ => 0
  | _ => 1

/-- Where our send sequence space ends: the end of the queued text, plus our FIN's octet until
the FIN is acknowledged (`Fin::None` and `Fin::Queued` count it: a CLOSE may still queue it).
`Conn::send` refuses text once SND.UNA + capacity + 4 reaches `LIMIT` (user.rs), so this end
stays 3 below `LIMIT` (`RowsInv.slot_wf`): no position a segment takes reaches `LIMIT`. -/
def sendEnd {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  textStart row + row.send_buffer.len.val +
    (match row.send.fin with
     | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0
     | _ => 1)

/-- `sendEnd` reads only the send variables and the send queue. -/
theorem sendEnd_congr {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (hs : row'.send = row.send)
    (hb : row'.send_buffer = row.send_buffer) : sendEnd row' = sendEnd row := by
  unfold sendEnd textStart; rw [hs, hb]

/-- CLOSE queuing the FIN keeps `sendEnd`: both `Fin::None` and `Fin::Queued` count the FIN's octet. -/
theorem sendEnd_fin_queued {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (hf : row.send.fin = .None)
    (hf' : row'.send.fin = .Queued) (hu : row'.send.una = row.send.una)
    (hi : row'.send.iss = row.send.iss) (hb : row'.send_buffer = row.send_buffer) :
    sendEnd row' = sendEnd row := by
  unfold sendEnd textStart; rw [hf, hf', hu, hi, hb]

/-- One ISN cycle of headroom while the ISS is still due (`Isn::Due`): seating it (`seat_syn_iss`,
lib.rs) moves SND.UNA, SND.MAX and the queue's start up by less than `CYCLE`, and
`Conn::send_past_limit` (user.rs) keeps `CYCLE` of room on every SEND. -/
def isnRoom {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  match row.incarnation.isn with
  | .Due => seq.CYCLE.val
  | .Seated => 0

theorem isnRoom_congr {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : row'.incarnation.isn = row.incarnation.isn) : isnRoom row' = isnRoom row := by
  unfold isnRoom; rw [h]

theorem isnRoom_le {Bf Rn : Type} (row : conn.Conn Bf Rn) : isnRoom row ≤ seq.CYCLE.val := by
  unfold isnRoom; split <;> omega

/-- Seating the ISS (`seat_syn_iss`, lib.rs) keeps the `slot_wf` send-space clause: the queue's start moves
from ISS + 1 to start + 1, less than CYCLE higher, and the CYCLE of headroom kept while the ISS was due
is dropped. -/
theorem sendCeil_seat {Bf Rn : Type} {row seated : conn.Conn Bf Rn} {start : U64}
    (hce : sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val)
    (hDue : row.incarnation.isn = conn.Isn.Due) (hiss : seq.CYCLE.val ≤ row.send.iss.val)
    (hUnaIss : row.send.una = row.send.iss)
    (hStartCy : start.val < seq.CYCLE.val + seq.CYCLE.val)
    (hS : seated.incarnation.isn = conn.Isn.Seated) (hbuf : seated.send_buffer = row.send_buffer)
    (hfin : seated.send.fin = row.send.fin) (huna : seated.send.una = start)
    (hiss' : seated.send.iss = start) (hNotSent : ∀ at', row.send.fin = conn.Fin.Sent at' → False) :
    sendEnd seated + 3 + isnRoom seated ≤ seq.LIMIT.val := by
  have hR : isnRoom row = seq.CYCLE.val := by unfold isnRoom; rw [hDue]
  have hS0 : isnRoom seated = 0 := by unfold isnRoom; rw [hS]
  rw [hS0]; rw [hR] at hce
  unfold sendEnd textStart at hce ⊢
  rw [hbuf, hfin, huna, hiss']
  rw [hUnaIss] at hce
  cases hf : row.send.fin with
  | Sent at' => exact (hNotSent at' hf).elim
  | None => simp only [hf] at hce ⊢; omega
  | Queued => simp only [hf] at hce ⊢; omega

/-- The `slot_wf` send-space clauses across a step that keeps the send variables and the ISN state and
does not grow the send queue. -/
theorem slotSpan_of_eqs {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (h : row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826 ∧
      sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val)
    (hs : row'.send = row.send) (hb : row'.send_buffer.len.val ≤ row.send_buffer.len.val)
    (hi : row'.incarnation.isn = row.incarnation.isn) :
    row'.send.max.val - row'.send.una.val + finRoom row'.send.fin ≤ 1073741826 ∧
      sendEnd row' + 3 + isnRoom row' ≤ seq.LIMIT.val := by
  refine ⟨by rw [hs]; exact h.1, ?_⟩
  have h2 := h.2
  rw [isnRoom_congr hi]
  unfold sendEnd textStart at h2 ⊢
  rw [hs]
  omega

end TcpLayerTopInv
