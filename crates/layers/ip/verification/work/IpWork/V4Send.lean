import FictionetLayerIpCounted.v4_ICMP
import FictionetLayerIpCounted.v4_send
import IpWork.FixedMessageWork
import IpWork.RouteCalls
import IpWork.SendCalls
import IpWork.SendKept
import IpWork.TableViews

/-! # Work of an IPv4 message from the host -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem v4.reply_to_work (waits : icmp.Icmp.Waits mem host.icmp) (ends : U32 × U32) (hop : fictionet_core.addresses.Address)
    (message : fictionet_proto_ip.icmp.Message) (data : Slice U8) :
    Bounded (v4.reply_to mem host ends hop message data)
      (20000 + 1000 * data.length + icmp.Icmp.slotBound host.icmp.len.val) := by
  unfold v4.reply_to
  apply Bounded.bind_tick_sub _ (by omega)
  apply Bounded.bind_lift; intro head zero
  apply Bounded.bind_lift; intro len one
  have size : len.val ≤ 28 + data.length := by
    have := Counted.uscalar_add_ok zero
    have := Counted.uscalar_add_ok one
    have : v4.HEADER.val = 20 := by simp [v4.HEADER, fictionet_proto_ip.ipv4.HEADER_MIN]
    scalar_tac
  apply Bounded.bind_sub (K₁ := 1000) (by bound_done) _ (by omega)
  intro _ _ _
  apply Bounded.bind_lift; intro _ _
  apply Bounded.bind_sub (K₁ := 1000) (by bound_done) _ (by omega)
  intro _ _ _
  apply Bounded.bind_sub (K₁ := 1000) (by bound_done) _ (by omega)
  intro _ _ _
  apply Bounded.bind_sub (K₁ := 1000) (by bound_done) _ (by omega)
  intro _ _ _
  apply Bounded.bind_sub (icmp.Icmp.slot.work waits len) _ (by omega)
  rintro ⟨view, back⟩ _ run
  cases view with
  | none => exact Bounded.pure_le _ _
  | some out =>
  have sized := (icmp.Icmp.slot_keeps run).1 out rfl
  dsimp only
  apply Bounded.bind_lift; rintro ⟨_, back₁⟩ run₁
  apply Bounded.bind_sub (Bounded.copy_from_slice _ _ _) _ (by omega)
  intro _ _ _
  apply Bounded.bind_lift; rintro ⟨_, back₂⟩ run₂
  apply Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.write.work _ _) _ (by omega)
  rintro ⟨wrote, _⟩ _ _
  apply Bounded.bind_sub (K₁ := 0) (by
    cases wrote with
    | Err _ => exact Bounded.pure_le _ _
    | Ok _ =>
      exact Bounded.bind_sub (K₁ := 0) (by split <;> exact Bounded.pure_le _ _) (fun _ _ _ => Bounded.pure_le _ _) (Nat.le_refl 0)) _
    (by omega)
  rintro ⟨_, _⟩ _ _
  dsimp only
  split
  · apply Bounded.bind_lift; rintro ⟨view, back₃⟩ run₃
    have whole : view.length ≤ out.length := by
      have := Counted.len_le_index_mut_range_from run₃
      rwa [back_length run₂, back_length run₁] at this
    dsimp only
    apply Bounded.bind_sub (fictionet_proto_ip.Counted.icmp.seal4.work _) _ (by omega)
    rintro ⟨_, _⟩ _ -
    apply Bounded.bind_sub (K₁ := 5000) (by bound_done) _ (by omega)
    rintro ⟨_, _⟩ _ -
    apply Bounded.bind_sub (fictionet_proto_ip.Counted.ipv4.write.work _ _) _ (by omega)
    rintro ⟨_, _⟩ _ -
    dsimp only
    split
    · apply Bounded.bind_sub (K₁ := 1000) (by bound_done) _ (by omega)
      exact fun _ _ _ => Bounded.pure_le _ _
    · exact Bounded.pure_le _ _
  · exact Bounded.pure_le _ _

theorem v4.send_work (waits : icmp.Icmp.Waits mem host.icmp) (ends : U32 × U32) (message : fictionet_proto_ip.icmp.Message)
    (data : Slice U8) :
    Bounded (v4.send mem host ends message data)
      (21000 + 1000 * data.length + icmp.Icmp.slotBound host.icmp.len.val + 40 * (host.v4_len.val + host.routes4_len.val)) := by
  have reply := v4.reply_to_work waits
  unfold v4.send
  bound_done_split

end fictionet_layer_ip.Counted
