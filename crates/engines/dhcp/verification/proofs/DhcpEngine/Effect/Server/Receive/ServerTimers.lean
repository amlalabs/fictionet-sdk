import DhcpEngine.Effect.Server.Receive.SevenEighths
import DhcpEngine.Effect.Server.Receive.InfiniteTimers
import DhcpEngine.Effect.Server.Receive.TimersOrdered
import DhcpEngine.Effect.Server.Receive.LeaseHalf
import DhcpEngine.Effect.Values.Decode

/-! # `receive::server_timers`, the one place proofs read it

`server_timers d t1 t2 word`: the renewal and rebinding times the server
offers on a lease of `d`. For a finite lease: the configured timers, each
defaulting to half (`renewWord`) and seven eighths (`seven_eighths`,
`rebindWord`) of the lease plus a fuzz below a sixteenth of the lease drawn
from the client's `word` (`fuzzWord`), when they are in order
(`timers_ordered`); else those defaults. For an infinite lease:
`infinite_timers`.

Form: branching (three outcomes). `ServerTimersRun` has one constructor per
outcome and `server_timers_effect` is the iff. It is the only proof that
unfolds `receive::server_timers`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- The fuzz added to both default timers: none below 16 seconds, else the
client's word modulo a sixteenth of the lease. -/
def fuzzWord (n word : U32) : U32 :=
  if n.val < 16 then 0#u32 else ⟨BitVec.ofNat 32 (word.val % (n.val / 16))⟩

/-- The default renewal time: half the lease plus the fuzz. -/
def renewWord (n word : U32) : U32 := ⟨BitVec.ofNat 32 (n.val / 2 + (fuzzWord n word).val)⟩

/-- The default rebinding time: seven eighths of the lease plus the fuzz. -/
def rebindWord (n word : U32) : U32 :=
  ⟨BitVec.ofNat 32 (7 * n.val / 8 + (fuzzWord n word).val)⟩

theorem fuzzWord_le (n word : U32) : (fuzzWord n word).val ≤ n.val / 16 := by
  unfold fuzzWord
  split
  · simp
  · rename_i h
    have hw := DhcpEngineValues.u32_lt word
    have hn := DhcpEngineValues.u32_lt n
    show (BitVec.ofNat 32 (word.val % (n.val / 16))).toNat ≤ n.val / 16
    rw [BitVec.toNat_ofNat]
    have : word.val % (n.val / 16) < n.val / 16 := Nat.mod_lt _ (by omega)
    have : word.val % (n.val / 16) % 2 ^ 32 = word.val % (n.val / 16) :=
      Nat.mod_eq_of_lt (by omega)
    omega

theorem renewWord_val (n word : U32) :
    (renewWord n word).val = n.val / 2 + (fuzzWord n word).val := by
  have := DhcpEngineValues.u32_lt n
  have := fuzzWord_le n word
  show (BitVec.ofNat 32 (n.val / 2 + (fuzzWord n word).val)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem rebindWord_val (n word : U32) :
    (rebindWord n word).val = 7 * n.val / 8 + (fuzzWord n word).val := by
  have := DhcpEngineValues.u32_lt n
  have := fuzzWord_le n word
  show (BitVec.ofNat 32 (7 * n.val / 8 + (fuzzWord n word).val)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- A run of `server_timers`, one constructor per outcome. -/
inductive ServerTimersRun (t1 t2 : Option Duration) (word : U32) :
    Duration → Option Duration × Option Duration → Prop
  /-- An infinite lease: `infinite_timers`. -/
  | infinite {r : Option Duration × Option Duration}
      (timers : server.receive.infinite_timers t1 t2 = ok r) :
      ServerTimersRun t1 t2 word .Infinity r
  /-- A finite lease, the timers in order: those timers. -/
  | ordered {n : U32}
      (ordered : server.receive.timers_ordered (.Seconds n) (t1.getD (.Seconds (renewWord n word)))
        (t2.getD (.Seconds (rebindWord n word))) = ok true) :
      ServerTimersRun t1 t2 word (.Seconds n)
        (some (t1.getD (.Seconds (renewWord n word))), some
            (t2.getD (.Seconds (rebindWord n word))))
  /-- A finite lease, the timers out of order: the defaults. -/
  | defaults {n : U32}
      (ordered : server.receive.timers_ordered (.Seconds n) (t1.getD (.Seconds (renewWord n word)))
        (t2.getD (.Seconds (rebindWord n word))) = ok false) :
      ServerTimersRun t1 t2 word (.Seconds n)
        (some (.Seconds (renewWord n word)), some (.Seconds (rebindWord n word)))

/-- A finite lease's run, its arithmetic done. -/
private theorem seconds_eq (n : U32) (t1 t2 : Option Duration) (word : U32) :
    server.receive.server_timers (.Seconds n) t1 t2 word =
      (do
        let b ← server.receive.timers_ordered (.Seconds n) (t1.getD (.Seconds (renewWord n word)))
          (t2.getD (.Seconds (rebindWord n word)))
        if b then ok (some (t1.getD (.Seconds (renewWord n word))),
            some (t2.getD (.Seconds (rebindWord n word))))
        else ok (some (.Seconds (renewWord n word)), some (.Seconds (rebindWord n word)))) := by
  have hn := DhcpEngineValues.u32_lt n
  have hfl := fuzzWord_le n word
  have hfz : (if n < 16#u32 then ok 0#u32 else do
      let i ← n / 16#u32
      word % i) = ok (fuzzWord n word) := by
    unfold fuzzWord
    by_cases h16 : n < 16#u32
    · have h16' : n.val < 16 := h16
      simp only [h16, h16', ↓reduceIte]
    · have h16' : ¬ n.val < 16 := h16
      simp only [h16, h16', ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (U32.div_spec n (y := 16#u32) (by simp))
      have hiv' : i.val = n.val / 16 := by rw [hiv]; rfl
      rw [hi, bind_ok]
      obtain ⟨r, hr, hrv⟩ := ok_of_spec (U32.rem_spec (x := word) (y := i) (by
        intro h0; rw [hiv'] at h0; omega))
      rw [hr]
      congr 1
      apply UScalar.eq_of_val_eq
      have hw := DhcpEngineValues.u32_lt word
      show r.val = (BitVec.ofNat 32 (word.val % (n.val / 16))).toNat
      rw [BitVec.toNat_ofNat, hrv, hiv']
      exact (Nat.mod_eq_of_lt (by have := Nat.mod_le word.val (n.val / 16); omega)).symm
  have hh := div_two_eq n
  have hhv := halfWord_val n.val hn
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U32.add_spec (x := halfWord n.val) (y := fuzzWord n word)
    (by rw [hhv]; scalar_tac))
  have he1 : i1 = renewWord n word := by
    apply UScalar.eq_of_val_eq
    rw [hi1v, hhv, renewWord_val]
  have hs := seven_eighths_eq n
  have hsv := sevenEighthsWord_val n
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
    (U32.add_spec (x := sevenEighthsWord n) (y := fuzzWord n word) (by rw [hsv]; scalar_tac))
  have he3 : i3 = rebindWord n word := by
    apply UScalar.eq_of_val_eq
    rw [hi3v, hsv, rebindWord_val]
  unfold server.receive.server_timers
  dsimp only
  rw [hfz, bind_ok, hh, bind_ok, hi1, bind_ok, hs, bind_ok, hi3, bind_ok, he1, he3]
  cases t1 <;> cases t2 <;> simp only [bind_ok, Option.getD_none, Option.getD_some]

/-- The effect lemma of `receive::server_timers`. -/
theorem server_timers_effect (d : Duration) (t1 t2 : Option Duration) (word : U32)
    (r : Option Duration × Option Duration) :
    server.receive.server_timers d t1 t2 word = ok r ↔ ServerTimersRun t1 t2 word d r := by
  cases d with
  | Infinity =>
    unfold server.receive.server_timers
    constructor
    · intro h; exact .infinite h
    · intro hr; cases hr with
      | infinite h => exact h
  | Seconds n =>
    rw [seconds_eq]
    constructor
    · intro h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ok_inj h
        exact .defaults hb
      · simp only [↓reduceIte] at h
        cases ok_inj h
        exact .ordered hb
    · intro hr
      cases hr with
      | ordered hb => simp only [hb, bind_ok, ↓reduceIte]
      | defaults hb => simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte]

end DhcpServerRecv
