import FictionetLayerTcp.Groups.ring_Ring_capacity
import Library
import FictionetLayerTcp.Groups.arrive_Conn_offer_window
import FictionetLayerTcp.Groups.conn_Conn_window_offered

/-! # `Conn::offer_window`, the one place proofs read it

`Conn::offer_window self` reads `Conn::window_offered`, scales it down by
`agreed.receive_shift`, caps the unscaled field at `65535` via `seq::min64`,
scales back up by `agreed.receive_shift`, adds `RCV.NXT`, takes `seq::max64`
with the current `recv.edge`, and updates `recv.edge`.

`offer_window_effect` states a run as `OfferWindowRun`. This is the only file
that unfolds `arrive.Conn.offer_window`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.offer_window` produces: reads `window_offered`,
shifts right by `receive_shift`, caps at `65535`, shifts left by
`receive_shift`, adds `RCV.NXT`, takes `max64` with `recv.edge`, and writes
only `recv.edge`. -/
inductive OfferWindowRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- Reads `window_offered`, scales down and caps at `65535`, scales back up,
  adds `RCV.NXT`, takes `max64` with `recv.edge`, and updates `recv.edge`. -/
  | offered {offered unscaled field scaled candidate new_edge : U64}
      (offered_ok : conn.Conn.window_offered iR iM eR eM self = ok offered)
      (shr_ok : offered >>> self.incarnation.agreed.receive_shift = ok unscaled)
      (min_ok : seq.min64 unscaled 65535#u64 = ok field)
      (shl_ok : field <<< self.incarnation.agreed.receive_shift = ok scaled)
      (add_ok : self.incarnation.recv.next + scaled = ok candidate)
      (max_ok : seq.max64 self.incarnation.recv.edge candidate = ok new_edge) :
      OfferWindowRun self
        { self with incarnation :=
          { self.incarnation with recv :=
            { self.incarnation.recv with edge := new_edge } } }

/-- Forward direction of `offer_window_effect`. -/
theorem offer_window_to_run {self out : conn.Conn B E}
    (h : arrive.Conn.offer_window iR iM eR eM self = ok out) :
    OfferWindowRun iR iM eR eM self out := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨offered, hoffered, h⟩ := Library.bind_ok_inv h
  obtain ⟨unscaled, hshr, h⟩ := Library.bind_ok_inv h
  obtain ⟨field, hmin, h⟩ := Library.bind_ok_inv h
  obtain ⟨scaled, hshl, h⟩ := Library.bind_ok_inv h
  obtain ⟨cand, hadd, h⟩ := Library.bind_ok_inv h
  obtain ⟨edge', hmax, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact .offered hoffered hshr hmin hshl hadd hmax

/-- Backward direction of `offer_window_effect`. -/
theorem offer_window_of_run {self out : conn.Conn B E}
    (run : OfferWindowRun iR iM eR eM self out) :
    arrive.Conn.offer_window iR iM eR eM self = ok out := by
  unfold arrive.Conn.offer_window
  match run with
  | .offered (offered_ok := hoffered) (shr_ok := hshr) (min_ok := hmin)
      (shl_ok := hshl) (add_ok := hadd) (max_ok := hmax) =>
    rw [hoffered, bind_ok, hshr, bind_ok, hmin, bind_ok, hshl, bind_ok,
      hadd, bind_ok, hmax, bind_ok]

/-- `arrive.Conn.offer_window` succeeds with `out` iff `OfferWindowRun` holds. -/
theorem offer_window_effect (self out : conn.Conn B E) :
    arrive.Conn.offer_window iR iM eR eM self = ok out ↔
      OfferWindowRun iR iM eR eM self out :=
  ⟨offer_window_to_run iR iM eR eM, offer_window_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.offer_window` produces the same connection. -/
theorem OfferWindowRun.det {self out1 out2 : conn.Conn B E}
    (h1 : OfferWindowRun iR iM eR eM self out1)
    (h2 : OfferWindowRun iR iM eR eM self out2) :
    out1 = out2 :=
  Library.ok_inj ((offer_window_of_run iR iM eR eM h1).symm.trans
    (offer_window_of_run iR iM eR eM h2))

end TcpEffect
