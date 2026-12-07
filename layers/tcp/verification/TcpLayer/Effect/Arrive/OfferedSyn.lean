import FictionetLayerTcp.Groups.arrive_Conn_offered_syn
import Library

/-! # `Conn::offered_syn`, the one place proofs read it

`Conn::offered_syn self field` adds the unscaled SYN window `field` to
`RCV.NXT`, takes the maximum with the current `recv.edge`, and updates
`recv.edge`.

`offered_syn_effect` states a run as `OfferedSynRun`. This is the only file
that unfolds `arrive.Conn.offered_syn`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.offered_syn` does: adds `u64::from(field)` to
`RCV.NXT`, takes `max64` with `recv.edge`, and writes only `recv.edge`. -/
inductive OfferedSynRun (self : conn.Conn B E) (field : U16) : conn.Conn B E → Prop
  /-- Adds `u64::from(field)` to `RCV.NXT`, takes `max64` with `recv.edge`, and
  writes only `recv.edge`. -/
  | offered {candidate new_edge : U64}
      (add_ok : self.incarnation.recv.next + core.convert.num.FromU64U16.from field = ok candidate)
      (max_ok : seq.max64 self.incarnation.recv.edge candidate = ok new_edge) :
      OfferedSynRun self field
        { self with incarnation :=
          { self.incarnation with recv :=
            { self.incarnation.recv with edge := new_edge } } }

/-- Forward direction of `offered_syn_effect`. -/
theorem offered_syn_to_run {self : conn.Conn B E} {field : U16} {out : conn.Conn B E}
    (h : arrive.Conn.offered_syn iR iM eR eM self field = ok out) :
    OfferedSynRun self field out := by
  unfold arrive.Conn.offered_syn at h
  simp only [lift, bind_ok] at h
  obtain ⟨cand, hadd, h⟩ := Library.bind_ok_inv h
  obtain ⟨edge', hmax, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact .offered hadd hmax

/-- Backward direction of `offered_syn_effect`. -/
theorem offered_syn_of_run {self : conn.Conn B E} {field : U16} {out : conn.Conn B E}
    (run : OfferedSynRun self field out) :
    arrive.Conn.offered_syn iR iM eR eM self field = ok out := by
  unfold arrive.Conn.offered_syn
  match run with
  | .offered (add_ok := hadd) (max_ok := hmax) =>
    simp only [lift, bind_ok, hadd, hmax]

/-- `arrive.Conn.offered_syn` succeeds with `out` iff `OfferedSynRun` holds. -/
theorem offered_syn_effect (self : conn.Conn B E) (field : U16) (out : conn.Conn B E) :
    arrive.Conn.offered_syn iR iM eR eM self field = ok out ↔ OfferedSynRun self field out :=
  ⟨offered_syn_to_run iR iM eR eM, offered_syn_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.offered_syn` produces the same connection. -/
theorem OfferedSynRun.det {self : conn.Conn B E} {field : U16} {out1 out2 : conn.Conn B E}
    (h1 : OfferedSynRun self field out1) (h2 : OfferedSynRun self field out2) :
    out1 = out2 := by
  match h1 with
  | .offered (add_ok := hadd1) (max_ok := hmax1) =>
    match h2 with
    | .offered (add_ok := hadd2) (max_ok := hmax2) =>
      cases Library.ok_inj (hadd1.symm.trans hadd2)
      cases Library.ok_inj (hmax1.symm.trans hmax2)
      rfl

end TcpEffect
