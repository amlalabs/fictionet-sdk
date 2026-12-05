import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L3Loop

/-! # `tick::udp_wait`, the one place proofs read it

`udp_wait row config all_in` is the earliest time at which one of the
lookup's servers that is next in turn (`lookup::is_next`) and has a
configured source of its family (`Config::source_for`) is due
(`server_next`), or `none` when no server qualifies. It folds over the
servers; `udp_wait_effect` states a run as `UdpWaitRun`, the fold's
iterations (`LoopFold`) with one `UdpWaitStep` per server; this file is the
only proof that unfolds `tick.udp_wait` or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {S A P X : Usize}

/-- The earlier of the time so far and `time`. -/
def udpWaitMin : Option U64 → U64 → U64
  | none, time => time
  | some old, time => if time < old then time else old

/-- What server `j` does to the earliest time so far. -/
inductive UdpWaitStep (row : Pending S A) (c : Config P X) (all_in : Bool) :
    Usize → Option U64 → Option U64 → Prop
  /-- Past the server table: kept. -/
  | far {j : Usize} {best : Option U64} (past : ¬ j.val < S.val) : UdpWaitStep row c all_in j best best
  /-- Not next in turn: kept. -/
  | notNext {j : Usize} {best : Option U64}
      (next : lookup.is_next row j c.retry_limit all_in = ok false) :
      UdpWaitStep row c all_in j best best
  /-- No source of the server's family: kept. -/
  | noSource {j : Usize} {best : Option U64} {remote : Endpoint} {src : Usize}
      (next : lookup.is_next row j c.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers j = ok remote)
      (source : tick.Config.source_for c remote = ok src)
      (none : ¬ src.val < c.source_count.val) : UdpWaitStep row c all_in j best best
  /-- A server with a source, due at `time`: the earlier of the two. -/
  | due {j : Usize} {best : Option U64} {remote : Endpoint} {src : Usize} {time : U64}
      (next : lookup.is_next row j c.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers j = ok remote)
      (source : tick.Config.source_for c remote = ok src)
      (below : src.val < c.source_count.val)
      (at_j : Array.index_usize row.server_next j = ok time) :
      UdpWaitStep row c all_in j best (some (udpWaitMin best time))

/-- What a run of `udp_wait` answered: the fold over the lookup's servers
from no time. -/
inductive UdpWaitRun (row : Pending S A) (c : Config P X) (all_in : Bool) : Option U64 → Prop
  | run {n : Usize} {r : Option U64} (count : lookup.server_count row.request = ok n)
      (steps : LoopFold n (UdpWaitStep row c all_in) 0#usize none r) : UdpWaitRun row c all_in r

private theorem udp_wait_loop_iff (row : Pending S A) (c : Config P X) (all_in : Bool)
    (n start : Usize) (best r : Option U64) :
    tick.udp_wait_loop row.request row.current row.attempts row.attempt_count row.removed
        row.round row.round_count row.sent row.sent_count row.udp_sends row.tcp_sends row.next
        row.server_next row.remaining row.tcp row.edns row.udp_size row.middle_size_tried
        row.preferred c.work_limit c.max_retained c.max_lookups c.udp_receive c.udp_minimum
        c.no_history c.retry_limit c.tcp_wait c.server_idle c.sources c.source_count c.excluded
        c.excluded_count c.unicast c.unicast_count all_in c.retry_limit n best start = ok r ↔
      LoopFold n (UdpWaitStep row c all_in) start best r := by
  apply loopFold_iff (fun best i => tick.udp_wait_loop row.request row.current row.attempts
    row.attempt_count row.removed row.round row.round_count row.sent row.sent_count
    row.udp_sends row.tcp_sends row.next row.server_next row.remaining row.tcp row.edns
    row.udp_size row.middle_size_tried row.preferred c.work_limit c.max_retained c.max_lookups
    c.udp_receive c.udp_minimum c.no_history c.retry_limit c.tcp_wait c.server_idle c.sources
    c.source_count c.excluded c.excluded_count c.unicast c.unicast_count all_in c.retry_limit n
    best i)
  · intro best i r hge
    have hn : ¬ i < n := by scalar_tac
    conv_lhs => unfold tick.udp_wait_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (ok_inj h).symm, fun h => by rw [h]⟩
  · intro best i i1 r hlt inc
    have hl : i < n := by scalar_tac
    conv_lhs => unfold tick.udp_wait_loop
    simp only [hl, ↓reduceIte]
    by_cases hS : i < S
    · simp only [hS, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨⟨l1, best1⟩, hp, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair, inc, bind_ok] at h
        obtain ⟨b3, hb3, hp⟩ := bind_ok_inv hp
        cases b3 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hp)
          exact ⟨_, .notNext hb3, h⟩
        | true =>
          simp only [↓reduceIte] at hp
          obtain ⟨remote, toward, hp⟩ := bind_ok_inv hp
          obtain ⟨src, source, hp⟩ := bind_ok_inv hp
          obtain ⟨o1, ho1, hp⟩ := bind_ok_inv hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hp)
          by_cases hc : src < c.source_count
          · simp only [hc, ↓reduceIte] at ho1
            obtain ⟨time, at_j, ho1⟩ := bind_ok_inv ho1
            obtain ⟨i19, hi19, ho1⟩ := bind_ok_inv ho1
            have hpick : i19 = udpWaitMin best time := by
              cases best with
              | none => exact (ok_inj hi19).symm
              | some old =>
                simp only [udpWaitMin]
                by_cases ht : time < old
                · simp only [ht, ↓reduceIte] at hi19 ⊢; exact (ok_inj hi19).symm
                · simp only [ht, ↓reduceIte] at hi19 ⊢; exact (ok_inj hi19).symm
            rw [← ok_inj ho1, hpick] at h
            exact ⟨_, .due hb3 toward source (by scalar_tac) at_j, h⟩
          · simp only [hc, ↓reduceIte] at ho1
            rw [← ok_inj ho1] at h
            exact ⟨_, .noSource hb3 toward source (by scalar_tac), h⟩
      · rintro ⟨best', st, h⟩
        cases st with
        | far past => exact absurd (by scalar_tac) past
        | notNext next =>
          rw [next, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, inc]
          exact h
        | @noSource _ src next toward source none =>
          have hc : ¬ src < c.source_count := fun hc => none (by scalar_tac)
          rw [next, bind_ok]
          simp only [↓reduceIte, toward, bind_ok]
          rw [source, bind_ok]
          simp only [hc, ↓reduceIte, bind_ok, uncurry_apply_pair, inc]
          exact h
        | @due _ src time next toward source below at_j =>
          have hc : src < c.source_count := by scalar_tac
          rw [next, bind_ok]
          simp only [↓reduceIte, toward, bind_ok]
          rw [source, bind_ok]
          simp only [hc, ↓reduceIte, at_j, bind_ok]
          cases best with
          | none => simp only [bind_ok, uncurry_apply_pair, inc]; exact h
          | some old =>
            simp only [udpWaitMin] at h
            by_cases ht : time < old
            · simp only [ht, ↓reduceIte, bind_ok, uncurry_apply_pair, inc] at h ⊢; exact h
            · simp only [ht, ↓reduceIte, bind_ok, uncurry_apply_pair, inc] at h ⊢; exact h
    · simp only [hS, ↓reduceIte, bind_ok, uncurry_apply_pair, inc]
      constructor
      · intro h; exact ⟨_, .far (by scalar_tac), h⟩
      · rintro ⟨best', st, h⟩
        cases st with
        | far => exact h
        | notNext => exact h
        | noSource _ toward => exact absurd (by have := loopIndex_lt toward; scalar_tac) hS
        | due _ toward => exact absurd (by have := loopIndex_lt toward; scalar_tac) hS

/-- The effect lemma of `tick::udp_wait`. -/
theorem udp_wait_effect (row : Pending S A) (c : Config P X) (all_in : Bool) (r : Option U64) :
    tick.udp_wait row c all_in = ok r ↔ UdpWaitRun row c all_in r := by
  unfold tick.udp_wait
  constructor
  · intro h
    obtain ⟨n, count, h⟩ := bind_ok_inv h
    exact .run count ((udp_wait_loop_iff row c all_in n 0#usize none r).mp h)
  · intro run
    cases run with
    | run count steps =>
      rw [count, bind_ok]
      exact (udp_wait_loop_iff row c all_in _ 0#usize none r).mpr steps

end DnsEffect.Tick
