import FictionetEngineDhcp.Groups.Client_clear_offers_loop
import DhcpEngine.Effect.Client.Draw
import FictionetEngineDhcp.Groups.Client_restart

/-! # `Client::restart`, the one place proofs read it

Form: Run + iff (`RestartRun`, `restart_effect`).

`restart` sends the client back to INIT: it draws a jitter below 9 s,
schedules the next start `delay` plus one second plus the jitter from now,
takes one entropy word, drops the lease, the candidate, the chosen offer and
the remembered lease, empties the offer table (`Client.clear_offers`), and
forgets the exchange's selection time, tries, known-server flag and inform
address.

`restart_effect` states a run as `RestartRun`: the calls it makes and what
they answered. It is the only proof that unfolds `Client.restart`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::restart`: the jitter drawn, the next start at `at_`,
the entropy index moved to `index`, and the offer table emptied from the
client set back to INIT. -/
inductive RestartRun (c : Client B M V D W S OFFERS OUT) (entropy : E) (delay : U64) :
    Client B M V D W S OFFERS OUT → Prop
  | run {jitter at_ index : U64} {cleared : Client B M V D W S OFFERS OUT}
      (draw : draw EInst entropy c.entropy_index 9000#u64 = ok jitter)
      (fits : c.now.val + delay.val + 1000 ≤ U64.max)
      (at_val : at_.val = c.now.val + delay.val + 1000 + jitter.val)
      (index_val : index.val = c.entropy_index.val + 1)
      (clear : Client.clear_offers asRef cl inst
        { c with
          next_at := some at_, phase := Phase.Init, entropy_index := index,
          lease := none, candidate := none, chosen := none, remembered := none } = ok cleared) :
      RestartRun c entropy delay
        { cleared with
          choose_at := none, tries := 0#u64, known_tried := false, inform_address := none }

/-- The effect lemma of `Client::restart`. -/
theorem restart_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (delay : U64)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.restart asRef cl inst EInst c entropy delay = ok c' ↔
      RestartRun asRef cl inst EInst c entropy delay c' := by
  have h1000 : (1000#u64).val = 1000 := rfl
  have h1 : (1#u64).val = 1 := rfl
  constructor
  · intro h
    unfold Client.restart at h
    obtain ⟨jitter, hj, h⟩ := bind_eq_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
    obtain ⟨c2, hc2, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    have v := add_val hi
    have v1 := add_val hi1
    have v2 := add_val hi2
    have v3 := add_val hi3
    exact .run hj (by scalar_tac) (by omega) (by omega) hc2
  · intro r
    cases r with
    | @run jitter at_ index cleared hj fits hat hidx hc =>
      unfold Client.restart
      obtain ⟨i, hi, hiv⟩ := u64_add_ok c.now delay (by omega)
      obtain ⟨i1, hi1, hi1v⟩ := u64_add_ok i 1000#u64 (by omega)
      rw [hj, bind_ok, hi, bind_ok, hi1, bind_ok, (u64_add_iff i1 jitter at_).mpr (by omega),
        bind_ok, (u64_add_iff c.entropy_index 1#u64 index).mpr (by omega), bind_ok, hc, bind_ok]

end DhcpEffect
