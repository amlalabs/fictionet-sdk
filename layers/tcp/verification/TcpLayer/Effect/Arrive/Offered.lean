import FictionetLayerTcp.Groups.arrive_Conn_offered
import Library

/-! # `Conn::offered`, the one place proofs read it

`Conn::offered self field` shifts the advertised window `field` by
`agreed.receive_shift`, adds it to `RCV.NXT`, takes the maximum with the
current `recv.edge`, and updates `recv.edge`.

`offered_effect` states a run as `OfferedRun`. This is the only file that
unfolds `arrive.Conn.offered`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.offered` produces: shifts `field` by
`receive_shift`, adds `RCV.NXT`, takes `max64` with `recv.edge`, and writes
only `recv.edge`. -/
inductive OfferedRun (self : conn.Conn B E) (field : U16) : conn.Conn B E → Prop
  /-- Shifts `u64::from(field)` by `receive_shift`, adds `RCV.NXT`, takes
  `max64` with `recv.edge`, and updates `recv.edge`. -/
  | offered {scaled candidate new_edge : U64}
      (shift_ok : core.convert.num.FromU64U16.from field <<< self.incarnation.agreed.receive_shift =
        ok scaled)
      (add_ok : self.incarnation.recv.next + scaled = ok candidate)
      (max_ok : seq.max64 self.incarnation.recv.edge candidate = ok new_edge) :
      OfferedRun self field
        { self with incarnation :=
          { self.incarnation with recv :=
            { self.incarnation.recv with edge := new_edge } } }

/-- Every run of `arrive.Conn.offered` produces the same connection. -/
theorem OfferedRun.det {self : conn.Conn B E} {field : U16} {out1 out2 : conn.Conn B E}
    (h1 : OfferedRun self field out1) (h2 : OfferedRun self field out2) :
    out1 = out2 := by
  match h1 with
  | .offered (shift_ok := hs1) (add_ok := ha1) (max_ok := hm1) =>
    match h2 with
    | .offered (shift_ok := hs2) (add_ok := ha2) (max_ok := hm2) =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (ha1.symm.trans ha2)
      cases Library.ok_inj (hm1.symm.trans hm2)
      rfl

/-- Forward direction of `offered_effect`. -/
theorem offered_to_run {self out : conn.Conn B E} {field : U16}
    (h : arrive.Conn.offered iR iM eR eM self field = ok out) :
    OfferedRun self field out := by
  unfold arrive.Conn.offered at h
  simp only [lift, bind_ok] at h
  obtain ⟨scaled, hshift, h⟩ := Library.bind_ok_inv h
  obtain ⟨cand, hadd, h⟩ := Library.bind_ok_inv h
  obtain ⟨edge', hmax, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact .offered hshift hadd hmax

/-- Backward direction of `offered_effect`. -/
theorem offered_of_run {self out : conn.Conn B E} {field : U16}
    (run : OfferedRun self field out) :
    arrive.Conn.offered iR iM eR eM self field = ok out := by
  unfold arrive.Conn.offered
  match run with
  | .offered (shift_ok := hshift) (add_ok := hadd) (max_ok := hmax) =>
    simp only [lift, bind_ok, hshift, hadd, hmax]

/-- `arrive.Conn.offered` succeeds with `out` iff `OfferedRun` holds. -/
theorem offered_effect (self : conn.Conn B E) (field : U16) (out : conn.Conn B E) :
    arrive.Conn.offered iR iM eR eM self field = ok out ↔ OfferedRun self field out :=
  ⟨offered_to_run iR iM eR eM, offered_of_run iR iM eR eM⟩

end TcpEffect
