import IpWork.Loops.FixedBytes
import FictionetProtoIpCounted.ip_security_level
import FictionetProtoIpCounted.ipv6_options_loop
import Ipv4Options
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetProtoIpCounted.ip_check_v4_option_contents_loop
import FictionetProtoIpCounted.ip_next_v4_option
import FictionetProtoIpCounted.ip_option_breaks
import FictionetProtoIpCounted.ip_security_breaks
import FictionetProtoIpCounted.ipv6_missing_jumbo
import FictionetProtoIpCounted.ipv6_find_jumbo_loop

/-! # Bounds for variable-width list scans

Successful index advances strictly reduce the remaining input. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_proto_ip.Counted.ipv6.jumbo_value

namespace fictionet_proto_ip.Counted

theorem ipv6.find_jumbo_loop_rounds_le (p : Slice U8) (stop j : Usize) :
    Bounded (ipv6.find_jumbo_loop p stop j) ((stop.val - j.val) * 20) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [ipv6.find_jumbo_loop]
    bound_ite
    · rename_i h
      have IH : ∀ nxt, j.val < nxt.val →
          Bounded (ipv6.find_jumbo_loop p stop nxt) ((stop.val - nxt.val) * 20) :=
        fun nxt hn => ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done_split
    · bound_done

theorem ipv6.zeros_loop_rounds_le (p : Slice U8) (stop j : Usize) :
    Bounded (ipv6.zeros_loop p stop j) ((stop.val - j.val) * 2) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [ipv6.zeros_loop]
    bound_ite
    · rename_i h
      have IH : ∀ nxt, j.val < nxt.val →
          Bounded (ipv6.zeros_loop p stop nxt) ((stop.val - nxt.val) * 2) :=
        fun nxt hn => ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done_split
    · bound_done

theorem ipv6.zeros.work (p : Slice U8) (a b : Usize) :
    Bounded (ipv6.zeros p a b) (1 + (b.val - a.val) * 2) := by
  unfold ipv6.zeros
  bound_done_split

theorem ipv6.options_loop_rounds_le {R : Type _} (inst : ipv6.Recognizes R)
    (p : Slice U8) (stop base : Usize) (hop : Bool) (j padding count : Usize) :
    Bounded (ipv6.options_loop inst p stop base hop j padding count) ((stop.val - j.val) * 20) := by
  generalize hk : stop.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j padding count with
  | _ k ih =>
    subst hk
    rw [ipv6.options_loop]
    bound_ite
    · rename_i h
      have IH : ∀ nxt p' c', j.val < nxt.val →
          Bounded (ipv6.options_loop inst p stop base hop nxt p' c') ((stop.val - nxt.val) * 20) :=
        fun nxt p' c' hn => ih _ (by scalar_tac) nxt p' c' rfl
      clear ih
      bound_done_split
    · bound_done

theorem ip.check_v4_option_contents_loop_rounds_le (header : Array U8 60#usize)
    (length : Usize) (direction : ip.Direction) (j : Usize) (seen : U8)
    (hLen : length.val ≤ 60) :
    Bounded (ip.check_v4_option_contents_loop header length direction j seen)
      ((length.val - j.val) * 20) := by
  generalize hk : length.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j seen with
  | _ k ih =>
    subst hk
    rw [ip.check_v4_option_contents_loop]
    bound_ite
    · rename_i h
      have hn : j.val < length.val := by scalar_tac
      have hNext : ∀ nxt cost,
          (ip.next_v4_option header j length direction).run =
            ok (.Ok nxt, cost) → j.val < nxt.val := by
        intro nxt cost hrun
        have he := (ip.next_v4_option.erase header j length direction (.Ok nxt)).2 ⟨cost, hrun⟩
        have hs := Ipv4Options.next_spec header j length direction hn hLen
        rw [he, WP.spec_ok] at hs
        rcases hs with h | h | h | h | h
        · obtain ⟨_, hq⟩ := h
          cases hq
          exact hn
        · obtain ⟨_, q, hq, hqv⟩ := h
          cases hq
          omega
        · cases h.2.2
        · cases h.2.2.2.2.2
        · obtain ⟨_, _, hlo, _, _, q, hq, hqv⟩ := h
          cases hq
          omega
      have hBranch : ∀ r cost nxt,
          (ip.next_v4_option header j length direction).run = ok (r, cost) →
          core.result.Result.Insts.CoreOpsTry.branch r =
            ok (core.ops.control_flow.ControlFlow.Continue nxt) → j.val < nxt.val := by
        intro r cost nxt hrun hb
        cases r with
        | Ok v =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
          subst v
          exact hNext nxt cost hrun
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
      have IH : ∀ nxt v, j.val < nxt.val →
          Bounded (ip.check_v4_option_contents_loop header length direction nxt v)
            ((length.val - nxt.val) * 20) :=
        fun nxt v hn => ih _ (by scalar_tac) nxt v rfl
      clear ih
      bound_walk_split
      bound_prep
      all_goals
        first
        | scalar_tac
        | have hnxt := hBranch _ _ _ (by assumption) (by assumption)
          scalar_tac
    · bound_done

end fictionet_proto_ip.Counted
