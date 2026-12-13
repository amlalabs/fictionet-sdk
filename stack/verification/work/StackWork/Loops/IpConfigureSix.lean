import FictionetLayerIpCounted.Ip_configure6_loop
import IpWork.BuildAddrs
import IpLayer.Effect.Host.Add6
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of IP's IPv6 configuration, as the stack's `configure` calls it

`Ip.configure6` copies at most the given addresses into its configured set,
one round each, then `Ip.apply6` installs each assigned one with `Host.add6`
and revalidates the owed IPv6 sends once. The revalidation's work is a
parameter. -/

open Aeneas Aeneas.Std Result Counted
open fictionet_layer_ip.Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem configured6_work : Bounded CONFIGURED6 1 := by
  unfold CONFIGURED6
  bound_done

theorem ip_configure6_loop_work (addresses : Slice fictionet_layer_ip.Cidr6)
    (six : fictionet_layer_ip.Configured6) (at_ : Usize) :
    Bounded (Ip.configure6_loop addresses six at_)
      (((Slice.len addresses).val - at_.val) * 2 + 1) := by
  generalize hk : (Slice.len addresses).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing six at_ with
  | _ k ih =>
    subst hk
    rw [Ip.configure6_loop]
    have conf := configured6_work
    rw [show ((Slice.len addresses).val - at_.val) * 2 + 1 =
      1 + ((Slice.len addresses).val - at_.val) * 2 by omega]
    apply Bounded.bind conf
    intro limit
    bound_ite
    · rename_i hlt
      have hlt' : at_.val < (Slice.len addresses).val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        scalar_tac
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len addresses) hlt'
      have IH : ∀ six, Bounded (Ip.configure6_loop addresses six nxt)
          (((Slice.len addresses).val - nxt.val) * 2 + 1) :=
        fun six => ih _ (by scalar_tac) six nxt rfl
      clear ih
      bound_done_split
    · bound_done

/-- A configured-set copy ends at an index no past the given addresses. -/
theorem ip_configure6_loop_at_le (addresses : Slice fictionet_layer_ip.Cidr6)
    (six : fictionet_layer_ip.Configured6) (at_ : Usize)
    (r : fictionet_layer_ip.Configured6 × Usize)
    (run : fictionet_layer_ip.Ip.configure6_loop addresses six at_ = ok r)
    (start : at_.val ≤ (Slice.len addresses).val) :
    r.2.val ≤ (Slice.len addresses).val := by
  generalize hk : (Slice.len addresses).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing six at_ with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Ip.configure6_loop] at run
    obtain ⟨limit, _, run⟩ := bind_ok_inv run
    split at run
    · rename_i hlt
      have hlt' : at_.val < (Slice.len addresses).val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        scalar_tac
      obtain ⟨c, _, run⟩ := bind_ok_inv run
      obtain ⟨a, _, run⟩ := bind_ok_inv run
      obtain ⟨a1, _, run⟩ := bind_ok_inv run
      obtain ⟨nxt, hnxt, run⟩ := bind_ok_inv run
      obtain ⟨nxt', hnxt', hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len addresses) hlt'
      rw [hnxt'] at hnxt
      have e := Library.ok_inj hnxt
      subst e
      exact ih _ (by scalar_tac) _ _ run (by scalar_tac) rfl
    · have e := Library.ok_inj run
      subst e
      exact start

/-- `Host.add6` keeps the configured IPv6 set. -/
theorem host_add6_six (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (entry : fictionet_layer_ip.Cidr6) (r : Bool × fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (run : fictionet_layer_ip.Host.add6 mem host entry = ok r) : r.2.six = host.six := by
  rw [IpEffect.add6_eq] at run
  obtain ⟨valid, _, run⟩ := bind_ok_inv run
  split at run
  · obtain ⟨pair, _, run⟩ := bind_ok_inv run
    rcases pair with ⟨places, back⟩
    change (if (decide (host.v6_len ≥ Slice.len places) ||
      decide (host.v6_len ≥ host.address_limits.2)) = true then _ else _) = ok r at run
    split at run
    · have e := Library.ok_inj run
      subst e
      rfl
    · obtain ⟨updated, _, run⟩ := bind_ok_inv run
      obtain ⟨count, _, run⟩ := bind_ok_inv run
      have e := Library.ok_inj run
      subst e
      rfl
  · have e := Library.ok_inj run
    subst e
    rfl

theorem ip_apply6_loop_work (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) :
    Bounded (Ip.apply6_loop mem host at_) ((host.six.len.val - at_.val) * 5) := by
  generalize hk : host.six.len.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing host at_ with
  | _ k ih =>
    subst hk
    rw [Ip.apply6_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ host.six.len (by scalar_tac)
      have remaining : host.six.len.val - at_.val = (host.six.len.val - nxt.val) + 1 := by
        scalar_tac
      rw [remaining, Nat.add_mul, Nat.one_mul]
      rw [show (host.six.len.val - nxt.val) * 5 + 5 = 1 + (4 + (host.six.len.val - nxt.val) * 5)
        by omega]
      apply Bounded.bind_tick
      apply Bounded.bind_lift
      intro assigned _
      apply Bounded.bind_dep (K₁ := 4)
      · apply Bounded.ite_same
        · intro _
          apply Bounded.bind_lift
          intro cidr _
          apply (Bounded.bind (K₂ := 0) (Host.add6.work mem host cidr)
            (fun pair => by rcases pair with ⟨_, host2⟩; exact Bounded.pure host2)).mono
          omega
        · intro _
          exact Bounded.pure_le host 4
      · intro host1 c run
        have same : host1.six = host.six := by
          split at run
          · obtain ⟨cidr, c1, c2, read, run, _⟩ := run_bind_inv_explicit run
            obtain ⟨pair, c3, c4, added, run, _⟩ := run_bind_inv_explicit run
            rcases pair with ⟨b, host2⟩
            obtain ⟨eq, _⟩ := run_pure_value_ok run
            rw [eq]
            have native := (Host.add6.erase mem host cidr (b, host2)).mpr ⟨c3, added⟩
            exact host_add6_six mem host cidr (b, host2) native
          · obtain ⟨eq, _⟩ := run_pure_value_ok run
            rw [eq]
        apply Bounded.bind_lift
        intro at1 hat1
        rw [hnxt] at hat1
        have e := Library.ok_inj hat1
        subst e
        apply ih _ (by scalar_tac) host1 nxt
        rw [same]
    · bound_done

theorem ip_apply6_work (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (V : Nat)
    (revalidateCost : ∀ host, Bounded (Host.revalidate_owed6 mem host now) V) :
    Bounded (Ip.apply6 mem self now) (1 + self.host.six.len.val * 5 + V) := by
  unfold Ip.apply6
  have loop := ip_apply6_loop_work mem { self.host with v6_len := 0#usize } 0#usize
  have reval := revalidateCost
  bound_done_split

theorem ip_configure6_work (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (addresses : Slice fictionet_layer_ip.Cidr6) (gateway : U128) (V : Nat)
    (revalidateCost : ∀ host, Bounded (Host.revalidate_owed6 mem host now) V) :
    Bounded (Ip.configure6 mem self now addresses gateway)
      (3 + 7 * (Slice.len addresses).val + V) := by
  unfold Ip.configure6
  rw [show 3 + 7 * (Slice.len addresses).val + V =
    1 + (((Slice.len addresses).val - (0#usize).val) * 2 + 1 +
      (1 + (Slice.len addresses).val * 5 + V)) by simp; omega]
  apply Bounded.bind_tick
  apply Bounded.bind_dep (ip_configure6_loop_work addresses self.host.six 0#usize)
  rintro ⟨six, at_⟩ c run
  have native := (Ip.configure6_loop.erase addresses self.host.six 0#usize (six, at_)).mpr ⟨c, run⟩
  have le := ip_configure6_loop_at_le addresses self.host.six 0#usize (six, at_) native (by simp)
  simp only at le
  apply (ip_apply6_work mem _ now V revalidateCost).mono
  simp only
  omega

end fictionet_stack.Counted
