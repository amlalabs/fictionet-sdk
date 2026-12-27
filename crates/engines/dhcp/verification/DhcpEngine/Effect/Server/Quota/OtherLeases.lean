import FictionetEngineDhcp.Groups.server_quota_same_hardware_loop
import CoreProofs.Lemmas.Loop.For
import FictionetEngineDhcp.Groups.server_quota_other_lease
import FictionetEngineDhcp.Groups.server_quota_other_leases_loop

/-! # `quota::other_leases`, the one place proofs read it

`other_leases rows len now_s pool key hw`: counts the rows below `len` that
satisfy `other_lease`.

Form: fold loop (`Loop.LoopFold` over `OtherLeasesStep`). `other_leases_effect`
is the only proof that unfolds `server.quota.other_leases` or
`server.quota.other_leases_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerQuota

/-- One round of `quota::other_leases` at row `i`. -/
inductive OtherLeasesStep (rows : Slice server.Binding) (now_s : U64) (pool : Usize)
    (key : server.Key) (hw : server.Hardware) : Usize → Usize → Usize → Prop
  | hit {i cnt cnt' : Usize} {b : server.Binding}
      (read : Slice.index_usize rows i = ok b)
      (matched : server.quota.other_lease b now_s pool key hw = ok true)
      (inc : cnt + 1#usize = ok cnt') :
      OtherLeasesStep rows now_s pool key hw i cnt cnt'
  | miss {i cnt : Usize} {b : server.Binding}
      (read : Slice.index_usize rows i = ok b)
      (skipped : server.quota.other_lease b now_s pool key hw = ok false) :
      OtherLeasesStep rows now_s pool key hw i cnt cnt

theorem OtherLeasesStep.det {rows : Slice server.Binding} {now_s : U64} {pool : Usize}
    {key : server.Key} {hw : server.Hardware} {i cnt a b : Usize}
    (ha : OtherLeasesStep rows now_s pool key hw i cnt a)
    (hb : OtherLeasesStep rows now_s pool key hw i cnt b) : a = b := by
  match ha, hb with
  | .hit (inc := inc1) .., .hit (inc := inc2) .. =>
    exact Library.ok_inj (inc1.symm.trans inc2)
  | .hit (read := r1) (matched := m1) .., .miss (read := r2) (skipped := m2) .. =>
    cases Library.ok_inj (r1.symm.trans r2)
    cases Library.ok_inj (m1.symm.trans m2)
  | .miss (read := r1) (skipped := m1) .., .hit (read := r2) (matched := m2) .. =>
    cases Library.ok_inj (r1.symm.trans r2)
    cases Library.ok_inj (m1.symm.trans m2)
  | .miss .., .miss .. => rfl

private theorem other_leases_loop_effect (rows : Slice server.Binding) (len : Usize)
    (now_s : U64) (pool : Usize) (key : server.Key) (hw : server.Hardware) :
    ∀ i cnt r,
      server.quota.other_leases_loop rows len now_s pool key hw cnt i = ok r ↔
        Loop.LoopFold len (OtherLeasesStep rows now_s pool key hw) i cnt r := by
  apply Loop.loopFold_iff
    (fun cnt i => server.quota.other_leases_loop rows len now_s pool key hw cnt i)
    len (OtherLeasesStep rows now_s pool key hw)
  · intro cnt i r hge
    rw [server.quota.other_leases_loop]
    have hnot : ¬ (i < len) := fun h => hge ((UScalar.lt_equiv _ _).1 h)
    simp only [hnot, ↓reduceIte, ok.injEq, eq_comm]
  · intro cnt i i1 r hlt hi1
    have hlt' : i < len := (UScalar.lt_equiv _ _).2 hlt
    rw [server.quota.other_leases_loop]
    simp only [hlt', ↓reduceIte]
    constructor
    · intro h
      obtain ⟨b, hb, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨okb, hokb, h⟩ := Library.bind_eq_ok.1 h
      cases okb with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨cnt', hcnt', h⟩ := Library.bind_eq_ok.1 h
        rw [hi1, bind_ok] at h
        exact ⟨cnt', .hit hb hokb hcnt', h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok] at h
        exact ⟨cnt, .miss hb hokb, h⟩
    · rintro ⟨cnt', hst, hrest⟩
      match hst with
      | .hit (read := hb) (matched := hokb) (inc := hcnt') .. =>
        rw [hb, bind_ok, hokb, bind_ok]
        simp only [↓reduceIte, hcnt', bind_ok, hi1, hrest]
      | .miss (read := hb) (skipped := hokb) .. =>
        rw [hb, bind_ok, hokb, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi1, hrest]

/-- The effect lemma of `quota::other_leases`. -/
theorem other_leases_effect (rows : Slice server.Binding) (len : Usize)
    (now_s : U64) (pool : Usize) (key : server.Key) (hw : server.Hardware) (r : Usize) :
    server.quota.other_leases rows len now_s pool key hw = ok r ↔
      Loop.LoopFold len (OtherLeasesStep rows now_s pool key hw) 0#usize 0#usize r :=
  other_leases_loop_effect rows len now_s pool key hw 0#usize 0#usize r

end DhcpServerQuota
