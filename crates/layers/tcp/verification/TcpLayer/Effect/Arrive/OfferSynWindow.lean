import FictionetLayerTcp.Groups.arrive_Conn_offer_syn_window
import Library
import TcpLayer.Effect.Conn.Room

/-! # `Conn::offer_syn_window`, the one place proofs read it

`Conn::offer_syn_window self` reads `Conn::room`, caps it at `65535` via
`seq::min64`, adds it to `RCV.NXT`, and updates `recv.edge`.

`offer_syn_window_effect` states a run as `OfferSynWindowRun`. This is the
only file that unfolds `arrive.Conn.offer_syn_window`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The unscaled window's right edge, measured from RCV.NXT. -/
def synWindowEdge (row : conn.Conn B E) : Result U64 := do
  let room ← conn.Conn.room iR iM eR eM row
  let window ← seq.min64 room 65535#u64
  row.incarnation.recv.next + window

theorem synWindowEdge_send (row : conn.Conn B E) (send : conn.Sending) :
    synWindowEdge iR iM eR eM { row with incarnation.send := send } =
      synWindowEdge iR iM eR eM row := by
  unfold synWindowEdge
  simp only [conn.Conn.room_eq]

/-- The offer changes just the right edge of the receive window. -/
theorem offer_syn_window_eq (row : conn.Conn B E) :
    arrive.Conn.offer_syn_window iR iM eR eM row = (do
      let edge ← synWindowEdge iR iM eR eM row
      ok { row with incarnation.recv.edge := edge }) := by
  unfold arrive.Conn.offer_syn_window synWindowEdge
  simp only [Std.bind_assoc]

/-- What a run of `arrive.Conn.offer_syn_window` does: reads `room`, caps at
`65535`, adds `RCV.NXT`, and writes only `recv.edge`. -/
inductive OfferSynWindowRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- Reads `Conn.room`, caps at `65535`, adds `RCV.NXT`, and writes only
  `recv.edge`. -/
  | offer {room capped new_edge : U64}
      (room_ok : conn.Conn.room iR iM eR eM self = ok room)
      (min_ok : seq.min64 room 65535#u64 = ok capped)
      (add_ok : self.incarnation.recv.next + capped = ok new_edge) :
      OfferSynWindowRun self
        { self with incarnation :=
          { self.incarnation with recv :=
            { self.incarnation.recv with edge := new_edge } } }

/-- Forward direction of `offer_syn_window_effect`. -/
theorem offer_syn_window_to_run {self out : conn.Conn B E}
    (h : arrive.Conn.offer_syn_window iR iM eR eM self = ok out) :
    OfferSynWindowRun iR iM eR eM self out := by
  unfold arrive.Conn.offer_syn_window at h
  obtain ⟨room, hroom, h⟩ := Library.bind_ok_inv h
  obtain ⟨capped, hmin, h⟩ := Library.bind_ok_inv h
  obtain ⟨new_edge, hadd, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact .offer hroom hmin hadd

/-- Backward direction of `offer_syn_window_effect`. -/
theorem offer_syn_window_of_run {self out : conn.Conn B E}
    (run : OfferSynWindowRun iR iM eR eM self out) :
    arrive.Conn.offer_syn_window iR iM eR eM self = ok out := by
  unfold arrive.Conn.offer_syn_window
  match run with
  | .offer (room_ok := hroom) (min_ok := hmin) (add_ok := hadd) =>
    simp only [hroom, bind_ok, hmin, hadd]

/-- `arrive.Conn.offer_syn_window` succeeds with `out` iff `OfferSynWindowRun` holds. -/
theorem offer_syn_window_effect (self : conn.Conn B E) (out : conn.Conn B E) :
    arrive.Conn.offer_syn_window iR iM eR eM self = ok out ↔
      OfferSynWindowRun iR iM eR eM self out :=
  ⟨offer_syn_window_to_run iR iM eR eM, offer_syn_window_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.offer_syn_window` produces the same connection. -/
theorem OfferSynWindowRun.det {self out1 out2 : conn.Conn B E}
    (h1 : OfferSynWindowRun iR iM eR eM self out1)
    (h2 : OfferSynWindowRun iR iM eR eM self out2) :
    out1 = out2 :=
  Library.ok_inj ((offer_syn_window_of_run iR iM eR eM h1).symm.trans
    (offer_syn_window_of_run iR iM eR eM h2))

end TcpEffect
