import FictionetLayerIpCounted.v4_ICMP
import FictionetLayerIpCounted.v6_send
import IpWork.FixedMessageFrame
import IpWork.FixedMessageWork
import IpWork.RouteCalls
import IpWork.SendCalls
import IpWork.SendKept
import IpWork.TableViews

/-! # Work of an IPv6 message from the host -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The three runs of octets that a message is made of. -/
private theorem runs_length {data : Array (Slice U8) 3#usize} {a b c : Slice U8} (first : data.index_usize 0#usize = ok a)
    (second : data.index_usize 1#usize = ok b) (third : data.index_usize 2#usize = ok c) :
    (data.val.map (·.length)).sum = a.length + b.length + c.length := by
  match data, first, second, third with
  | ⟨.cons _ (.cons _ (.cons _ .nil))⟩, first, second, third =>
    cases Library.ok_inj first
    cases Library.ok_inj second
    cases Library.ok_inj third
    exact (Nat.add_assoc _ _ _).symm

theorem v6.send_work (waits : icmp.Icmp.Waits mem host.icmp) (ends : U128 × U128) (message : fictionet_proto_ip.icmp.Message)
    (data : Array (Slice U8) 3#usize) {n : Nat} (fits : (data.val.map (·.length)).sum ≤ n) :
    Bounded (v6.send mem host ends message data)
      (30000 + 1000 * n + icmp.Icmp.slotBound host.icmp.len.val + 40 * (host.v6_len.val + host.routes6_len.val)) := by
  unfold v6.send
  apply Bounded.bind_tick_sub _ (by omega)
  apply Bounded.bind_lift; intro head zero
  apply Bounded.bind_lift; intro a first
  apply Bounded.bind_lift; intro _ one
  apply Bounded.bind_lift; intro b second
  apply Bounded.bind_lift; intro _ two
  apply Bounded.bind_lift; intro c third
  apply Bounded.bind_lift; intro len three
  rw [runs_length first second third] at fits
  have size : len.val ≤ 48 + n := by
    have := Counted.uscalar_add_ok zero
    have := Counted.uscalar_add_ok one
    have := Counted.uscalar_add_ok two
    have := Counted.uscalar_add_ok three
    have : v6.HEADER.val = 40 := by simp [v6.HEADER, fictionet_proto_ip.ipv6.HEADER]
    scalar_tac
  apply Bounded.bind_sub (K₁ := 1000 + 40 * (host.v6_len.val + host.routes6_len.val))
    ((Host.next_hop6.work mem host _).mono (by bound_prep; omega)) _ (by omega)
  rintro hop _ -
  cases hop with
  | none => exact Bounded.pure_le _ _
  | some hop =>
  apply Bounded.bind_sub (icmp.Icmp.slot.work waits len) _ (by omega)
  rintro ⟨view, back⟩ _ run
  cases view with
  | none => exact Bounded.pure_le _ _
  | some out =>
  have sized := (icmp.Icmp.slot_keeps run).1 out rfl
  dsimp only
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; rintro ⟨_, back₁⟩ run₁
  apply Bounded.bind_sub (Bounded.copy_from_slice _ _ _) _ (by omega)
  intro _ _ _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; rintro ⟨_, back₂⟩ run₂
  apply Bounded.bind_sub (Bounded.copy_from_slice _ _ _) _ (by omega)
  intro _ _ _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_lift; rintro ⟨_, back₃⟩ run₃
  apply Bounded.bind_sub (Bounded.copy_from_slice _ _ _) _ (by omega)
  intro _ _ _
  apply Bounded.bind_lift; rintro ⟨_, back₄⟩ run₄
  apply Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.write.work _ _) _ (by omega)
  rintro ⟨status, _⟩ _ _
  cases status with
  | Err _ => exact Bounded.pure_le _ _
  | Ok n =>
  dsimp only
  split
  · apply Bounded.bind_lift; rintro ⟨view, back₅⟩ run₅
    dsimp only
    have whole : view.length ≤ out.length := by
      have := Counted.len_le_index_mut_range_from run₅
      rwa [back_length run₄, back_length run₃, back_length' run₂, back_length' run₁] at this
    apply Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.seal6.work _ _ _) _ (by omega)
    rintro ⟨_, _⟩ _ -
    apply Bounded.bind_sub (fictionet_proto_ip.Counted.ipv6.write.work _ _) _ (by omega)
    rintro ⟨_, _⟩ _ -
    refine Bounded.mono (K := 100) (by bound_walk; bound_prep; all_goals decide) ?_
    omega
  · exact Bounded.pure_le _ _

end fictionet_layer_ip.Counted
