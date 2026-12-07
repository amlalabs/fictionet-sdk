import FictionetLayerTcp.Groups.arrive_Conn_evict_highest_run
import Library

/-! # `Conn::evict_highest_run`, the one place proofs read it

`Conn::evict_highest_run self` drops the highest early run (`len - 1`) from
`self.early` (RFC 2018 section 8 reneging). When the evicted run's end equals
`recv_cold.early_fin`, the kept early FIN is forgotten (`early_fin := seq.FAR`);
otherwise `early_fin` is left unchanged.

`evict_highest_run_effect` states a run as `EvictHighestRunRun`. This is the
only file that unfolds `arrive.Conn.evict_highest_run`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.evict_highest_run` produces. -/
inductive EvictHighestRunRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- The evicted run held the early FIN: forgets `early_fin` (`seq.FAR`) and shrinks `early.len`. -/
  | forget_fin {last : Usize} {s : Slice assemble.Run} {r : assemble.Run}
      (sub_ok : self.early.len - 1#usize = ok last)
      (as_ref_ok : eR.as_ref self.early.rows = ok s)
      (index_ok : Slice.index_usize s last = ok r)
      (at_fin : r.«end» = self.incarnation.recv_cold.early_fin) :
      EvictHighestRunRun self
        { self with
          incarnation :=
            { self.incarnation with
              recv_cold := { self.incarnation.recv_cold with early_fin := seq.FAR } },
          early := { self.early with len := last } }
  /-- The evicted run did not hold the early FIN: only shrinks `early.len`. -/
  | keep_fin {last : Usize} {s : Slice assemble.Run} {r : assemble.Run}
      (sub_ok : self.early.len - 1#usize = ok last)
      (as_ref_ok : eR.as_ref self.early.rows = ok s)
      (index_ok : Slice.index_usize s last = ok r)
      (not_fin : r.«end» ≠ self.incarnation.recv_cold.early_fin) :
      EvictHighestRunRun self { self with early := { self.early with len := last } }

/-- Every run of `arrive.Conn.evict_highest_run` produces the same row. -/
theorem EvictHighestRunRun.det {self r1 r2 : conn.Conn B E}
    (h1 : EvictHighestRunRun eR self r1) (h2 : EvictHighestRunRun eR self r2) : r1 = r2 := by
  match h1 with
  | .forget_fin (sub_ok := hs1) (as_ref_ok := ha1) (index_ok := hi1) (at_fin := hf1) =>
    match h2 with
    | .forget_fin (sub_ok := hs2) .. =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      rfl
    | .keep_fin (sub_ok := hs2) (as_ref_ok := ha2) (index_ok := hi2) (not_fin := hnf2) =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (ha1.symm.trans ha2)
      cases Library.ok_inj (hi1.symm.trans hi2)
      exact absurd hf1 hnf2
  | .keep_fin (sub_ok := hs1) (as_ref_ok := ha1) (index_ok := hi1) (not_fin := hnf1) =>
    match h2 with
    | .forget_fin (sub_ok := hs2) (as_ref_ok := ha2) (index_ok := hi2) (at_fin := hf2) =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      cases Library.ok_inj (ha1.symm.trans ha2)
      cases Library.ok_inj (hi1.symm.trans hi2)
      exact absurd hf2 hnf1
    | .keep_fin (sub_ok := hs2) .. =>
      cases Library.ok_inj (hs1.symm.trans hs2)
      rfl

/-- Forward direction of `evict_highest_run_effect`. -/
theorem evict_highest_run_to_run {self out : conn.Conn B E}
    (h : arrive.Conn.evict_highest_run iR iM eR eM self = ok out) :
    EvictHighestRunRun eR self out := by
  unfold arrive.Conn.evict_highest_run at h
  obtain ⟨last, hsub, h⟩ := Library.bind_ok_inv h
  obtain ⟨s, has_ref, h⟩ := Library.bind_ok_inv h
  obtain ⟨r, hidx, h⟩ := Library.bind_ok_inv h
  by_cases hfin : r.«end» = self.incarnation.recv_cold.early_fin
  · simp only [hfin, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .forget_fin hsub has_ref hidx hfin
  · simp only [hfin, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .keep_fin hsub has_ref hidx hfin

/-- Backward direction of `evict_highest_run_effect`. -/
theorem evict_highest_run_of_run {self out : conn.Conn B E}
    (run : EvictHighestRunRun eR self out) :
    arrive.Conn.evict_highest_run iR iM eR eM self = ok out := by
  unfold arrive.Conn.evict_highest_run
  match run with
  | .forget_fin (sub_ok := hsub) (as_ref_ok := has_ref) (index_ok := hidx) (at_fin := hfin) =>
    simp only [hsub, bind_ok, has_ref, hidx, hfin, ↓reduceIte]
  | .keep_fin (sub_ok := hsub) (as_ref_ok := has_ref) (index_ok := hidx) (not_fin := hnf) =>
    simp only [hsub, bind_ok, has_ref, hidx, hnf, ↓reduceIte]

/-- `arrive.Conn.evict_highest_run` succeeds with `out` iff `EvictHighestRunRun` holds. -/
theorem evict_highest_run_effect (self out : conn.Conn B E) :
    arrive.Conn.evict_highest_run iR iM eR eM self = ok out ↔
      EvictHighestRunRun eR self out :=
  ⟨evict_highest_run_to_run iR iM eR eM, evict_highest_run_of_run iR iM eR eM⟩

/-- When the evicted run's end matches `early_fin`, `arrive.Conn.evict_highest_run`
forgets `early_fin` (`seq.FAR`) and shrinks `early.len`. -/
theorem evict_highest_run_forget_fin_eq (self : conn.Conn B E)
    {last : Usize} {s : Slice assemble.Run} {r : assemble.Run}
    (sub_ok : self.early.len - 1#usize = ok last)
    (as_ref_ok : eR.as_ref self.early.rows = ok s)
    (index_ok : Slice.index_usize s last = ok r)
    (at_fin : r.«end» = self.incarnation.recv_cold.early_fin) :
    arrive.Conn.evict_highest_run iR iM eR eM self =
      ok { self with
        incarnation :=
          { self.incarnation with
            recv_cold := { self.incarnation.recv_cold with early_fin := seq.FAR } },
        early := { self.early with len := last } } :=
  evict_highest_run_of_run iR iM eR eM (.forget_fin sub_ok as_ref_ok index_ok at_fin)

/-- When the evicted run's end differs from `early_fin`,
`arrive.Conn.evict_highest_run` leaves `early_fin` alone and shrinks `early.len`. -/
theorem evict_highest_run_keep_fin_eq (self : conn.Conn B E)
    {last : Usize} {s : Slice assemble.Run} {r : assemble.Run}
    (sub_ok : self.early.len - 1#usize = ok last)
    (as_ref_ok : eR.as_ref self.early.rows = ok s)
    (index_ok : Slice.index_usize s last = ok r)
    (not_fin : r.«end» ≠ self.incarnation.recv_cold.early_fin) :
    arrive.Conn.evict_highest_run iR iM eR eM self =
      ok { self with early := { self.early with len := last } } :=
  evict_highest_run_of_run iR iM eR eM (.keep_fin sub_ok as_ref_ok index_ok not_fin)

/-- A run changes only `early.len` and, when the evicted run held it,
`incarnation.recv_cold.early_fin`. -/
theorem EvictHighestRunRun.frame {self out : conn.Conn B E}
    (run : EvictHighestRunRun eR self out) :
    out = { self with
      incarnation :=
        { self.incarnation with
          recv_cold :=
            { self.incarnation.recv_cold with
              early_fin := out.incarnation.recv_cold.early_fin } },
      early := { self.early with len := out.early.len } } := by
  cases run <;> rfl

end TcpEffect
