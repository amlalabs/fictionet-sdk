import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::lease_options`, the one place proofs read it

`lease_options draft ctx d pool`: adds the lease time `d` (option 51) to
the draft, then the timers: the server's computed timers (`key_word`,
`server_timers`) give the candidates (`select::timer`) for T1 (58) and T2
(59), `choose_timers` picks which the reply carries, and each picked timer
is added in turn. The answer is whether every option fit, with the draft.

Form: branching (six outcomes). `LeaseChosen` is the part every outcome
past the lease time shares (the lease time added, the timers chosen);
`LeaseOptionsRun` has one constructor per outcome and
`lease_options_effect` is the iff. It is the only proof that unfolds
`receive::lease_options`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- The lease time added to `draft` (giving `d1`) and the timers `tm`
chosen. -/
inductive LeaseChosen (draft : server.select.Draft) (ctx : server.select.Context)
    (d : Duration) (pool : server.config.PoolRow) :
    server.select.Draft → server.receive.Timers → Prop
  | mk {a : Array U8 4#usize} {d1 : server.select.Draft} {w : U32} {t1 t2 : Option Duration}
      {a1 b1 : server.select.Timer} {tm : server.receive.Timers}
      (octets : server.reply.duration_octets d = ok a)
      (lease : server.select.Draft.push draft 51#u8 (Array.to_slice a) = ok (true, d1))
      (word : server.receive.key_word ctx.key = ok w)
      (timers : server.receive.server_timers d pool.renewal_time pool.rebinding_time w =
        ok (t1, t2))
      (renewal : server.select.timer ctx 58#u8 t1 = ok a1)
      (rebinding : server.select.timer ctx 59#u8 t2 = ok b1)
      (chosen : server.receive.choose_timers d a1 b1 = ok tm) :
      LeaseChosen draft ctx d pool d1 tm

/-- A run of `lease_options`, one constructor per outcome. -/
inductive LeaseOptionsRun (draft : server.select.Draft) (ctx : server.select.Context)
    (d : Duration) (pool : server.config.PoolRow) : Bool × server.select.Draft → Prop
  /-- No room for the lease time. -/
  | no_room {a : Array U8 4#usize} {d1 : server.select.Draft}
      (octets : server.reply.duration_octets d = ok a)
      (lease : server.select.Draft.push draft 51#u8 (Array.to_slice a) = ok (false, d1)) :
      LeaseOptionsRun draft ctx d pool (false, d1)
  /-- No timer chosen: the lease time alone. -/
  | bare {d1 : server.select.Draft} {tm : server.receive.Timers}
      (chosen : LeaseChosen draft ctx d pool d1 tm) (noT1 : tm.t1 = none) (noT2 : tm.t2 = none) :
      LeaseOptionsRun draft ctx d pool (true, d1)
  /-- T2 alone: whether it fits. -/
  | t2_only {d1 : server.select.Draft} {tm : server.receive.Timers} {v : Duration}
      {a2 : Array U8 4#usize} {r : Bool × server.select.Draft}
      (chosen : LeaseChosen draft ctx d pool d1 tm) (noT1 : tm.t1 = none) (t2 : tm.t2 = some v)
      (octets2 : server.reply.duration_octets v = ok a2)
      (push2 : server.select.Draft.push d1 59#u8 (Array.to_slice a2) = ok r) :
      LeaseOptionsRun draft ctx d pool r
  /-- T1 chosen, no room for it. -/
  | t1_full {d1 d2 : server.select.Draft} {tm : server.receive.Timers} {v : Duration}
      {a2 : Array U8 4#usize}
      (chosen : LeaseChosen draft ctx d pool d1 tm) (t1 : tm.t1 = some v)
      (octets1 : server.reply.duration_octets v = ok a2)
      (push1 : server.select.Draft.push d1 58#u8 (Array.to_slice a2) = ok (false, d2)) :
      LeaseOptionsRun draft ctx d pool (false, d2)
  /-- T1 alone, added. -/
  | t1_only {d1 d2 : server.select.Draft} {tm : server.receive.Timers} {v : Duration}
      {a2 : Array U8 4#usize}
      (chosen : LeaseChosen draft ctx d pool d1 tm) (t1 : tm.t1 = some v)
      (octets1 : server.reply.duration_octets v = ok a2)
      (push1 : server.select.Draft.push d1 58#u8 (Array.to_slice a2) = ok (true, d2))
      (noT2 : tm.t2 = none) :
      LeaseOptionsRun draft ctx d pool (true, d2)
  /-- T1 added, then T2: whether it fits. -/
  | both {d1 d2 : server.select.Draft} {tm : server.receive.Timers} {v v1 : Duration}
      {a2 a3 : Array U8 4#usize} {r : Bool × server.select.Draft}
      (chosen : LeaseChosen draft ctx d pool d1 tm) (t1 : tm.t1 = some v)
      (octets1 : server.reply.duration_octets v = ok a2)
      (push1 : server.select.Draft.push d1 58#u8 (Array.to_slice a2) = ok (true, d2))
      (t2 : tm.t2 = some v1)
      (octets2 : server.reply.duration_octets v1 = ok a3)
      (push2 : server.select.Draft.push d2 59#u8 (Array.to_slice a3) = ok r) :
      LeaseOptionsRun draft ctx d pool r

/-- The effect lemma of `receive::lease_options`. -/
theorem lease_options_effect (draft : server.select.Draft) (ctx : server.select.Context)
    (d : Duration) (pool : server.config.PoolRow) (r : Bool × server.select.Draft) :
    server.receive.lease_options draft ctx d pool = ok r ↔ LeaseOptionsRun draft ctx d pool r := by
  unfold server.receive.lease_options
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := bind_ok_iff.1 h
    simp only [lift, bind_ok] at h
    obtain ⟨b, d1, hp, h⟩ := bind_pair_ok_iff.1 h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      exact .no_room ha hp
    simp only [↓reduceIte] at h
    obtain ⟨w, hw, h⟩ := bind_ok_iff.1 h
    obtain ⟨t1, t2, ht, h⟩ := bind_pair_ok_iff.1 h
    obtain ⟨a1, ha1, h⟩ := bind_ok_iff.1 h
    obtain ⟨b1, hb1, h⟩ := bind_ok_iff.1 h
    obtain ⟨tm, htm, h⟩ := bind_ok_iff.1 h
    have ch : LeaseChosen draft ctx d pool d1 tm := .mk ha hp hw ht ha1 hb1 htm
    rcases h1 : tm.t1 with _ | v
    · rw [h1] at h
      rcases h2 : tm.t2 with _ | v1
      · rw [h2] at h
        cases ok_inj h
        exact .bare ch h1 h2
      · rw [h2] at h
        obtain ⟨a2, ha2, h⟩ := bind_ok_iff.1 h
        exact .t2_only ch h1 h2 ha2 h
    · rw [h1] at h
      obtain ⟨a2, ha2, h⟩ := bind_ok_iff.1 h
      obtain ⟨b2, d2, hp2, h⟩ := bind_pair_ok_iff.1 h
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h
        exact .t1_full ch h1 ha2 hp2
      simp only [↓reduceIte] at h
      rcases h2 : tm.t2 with _ | v1
      · rw [h2] at h
        cases ok_inj h
        exact .t1_only ch h1 ha2 hp2 h2
      · rw [h2] at h
        obtain ⟨a3, ha3, h⟩ := bind_ok_iff.1 h
        exact .both ch h1 ha2 hp2 h2 ha3 h
  · intro hr
    cases hr with
    | no_room ha hp =>
      rw [ha, bind_ok]
      simp only [lift, bind_ok]
      rw [bind_pair _ false _ _ hp]
      simp only [Bool.false_eq_true, ↓reduceIte]
    | bare ch h1 h2 =>
      cases ch with
      | mk ha hp hw ht ha1 hb1 htm =>
        rw [ha, bind_ok]
        simp only [lift, bind_ok]
        rw [bind_pair _ true _ _ hp]
        simp only [↓reduceIte, hw, bind_ok]
        rw [bind_pair _ _ _ _ ht]
        simp only [ha1, hb1, htm, bind_ok, h1, h2]
    | t2_only ch h1 h2 ha2 hp2 =>
      cases ch with
      | mk ha hp hw ht ha1 hb1 htm =>
        rw [ha, bind_ok]
        simp only [lift, bind_ok]
        rw [bind_pair _ true _ _ hp]
        simp only [↓reduceIte, hw, bind_ok]
        rw [bind_pair _ _ _ _ ht]
        simp only [ha1, hb1, htm, bind_ok, h1, h2, ha2, hp2]
    | t1_full ch h1 ha2 hp2 =>
      cases ch with
      | mk ha hp hw ht ha1 hb1 htm =>
        rw [ha, bind_ok]
        simp only [lift, bind_ok]
        rw [bind_pair _ true _ _ hp]
        simp only [↓reduceIte, hw, bind_ok]
        rw [bind_pair _ _ _ _ ht]
        simp only [ha1, hb1, htm, bind_ok, h1, ha2]
        rw [bind_pair _ false _ _ hp2]
        simp only [Bool.false_eq_true, ↓reduceIte]
    | t1_only ch h1 ha2 hp2 h2 =>
      cases ch with
      | mk ha hp hw ht ha1 hb1 htm =>
        rw [ha, bind_ok]
        simp only [lift, bind_ok]
        rw [bind_pair _ true _ _ hp]
        simp only [↓reduceIte, hw, bind_ok]
        rw [bind_pair _ _ _ _ ht]
        simp only [ha1, hb1, htm, bind_ok, h1, ha2]
        rw [bind_pair _ true _ _ hp2]
        simp only [↓reduceIte, h2]
    | both ch h1 ha2 hp2 h2 ha3 hp3 =>
      cases ch with
      | mk ha hp hw ht ha1 hb1 htm =>
        rw [ha, bind_ok]
        simp only [lift, bind_ok]
        rw [bind_pair _ true _ _ hp]
        simp only [↓reduceIte, hw, bind_ok]
        rw [bind_pair _ _ _ _ ht]
        simp only [ha1, hb1, htm, bind_ok, h1, ha2]
        rw [bind_pair _ true _ _ hp2]
        simp only [↓reduceIte, h2, ha3, bind_ok, hp3]

end DhcpServerRecv
