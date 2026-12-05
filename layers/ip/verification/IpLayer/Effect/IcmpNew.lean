import FictionetLayerIp

/-! # `icmp::Icmp::new`, the one place proofs read it

Effect relation characterizing every callee result and initial field value
produced by `icmp.Icmp.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

private theorem bind_ok_elim {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

/-- Witness data produced by `icmp::Icmp::new`. -/
structure IcmpNewWitness (Ms : Type _) where
  queueSlice : Slice icmp.Message
  queueFilled : Slice icmp.Message
  queueBack : Slice icmp.Message → Ms

/-- Pure effect relation of `icmp::Icmp::new`. -/
structure IcmpNewRun
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (w : IcmpNewWitness Ms) : Prop where
  queueMut : mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut queue =
    ok (w.queueSlice, w.queueBack)
  queueFill : core.slice.Slice.fill icmp.Message.Insts.CoreCloneClone w.queueSlice icmp.NO_MESSAGE =
    ok w.queueFilled
  queueEq : out.queue = w.queueBack w.queueFilled
  bytesEq : out.bytes = bytes
  countEq : out.count = layout.messages
  sizeEq : out.size = layout.message_bytes
  startEq : out.start = 0#usize
  lenEq : out.len = 0#usize

theorem icmp_new_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : icmp.Icmp.new mem queue bytes layout = ok out) :
    ∃ w, IcmpNewRun mem queue bytes layout out w := by
  unfold icmp.Icmp.new at h
  obtain ⟨⟨queueSlice, queueBack⟩, hmut, h⟩ := bind_ok_elim h
  obtain ⟨queueFilled, hfill, h⟩ := bind_ok_elim h
  obtain rfl := Result.ok_injective h
  exact ⟨{
    queueSlice := queueSlice
    queueFilled := queueFilled
    queueBack := queueBack
  }, {
    queueMut := hmut
    queueFill := hfill
    queueEq := rfl
    bytesEq := rfl
    countEq := rfl
    sizeEq := rfl
    startEq := rfl
    lenEq := rfl
  }⟩

theorem icmp_new_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) {w : IcmpNewWitness Ms}
    (r : IcmpNewRun mem queue bytes layout out w) :
    icmp.Icmp.new mem queue bytes layout = ok out := by
  unfold icmp.Icmp.new
  simp only [r.queueMut, r.queueFill, Std.bind_ok, Std.uncurry_apply_pair, ok.injEq]
  cases out
  have h1 := r.queueEq; have h2 := r.bytesEq; have h3 := r.countEq
  have h4 := r.sizeEq; have h5 := r.startEq; have h6 := r.lenEq
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  rfl

/-- Characterization of `icmp::Icmp::new` in terms of `IcmpNewRun`. -/
theorem icmp_new_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) :
    icmp.Icmp.new mem queue bytes layout = ok out ↔
      ∃ w, IcmpNewRun mem queue bytes layout out w :=
  ⟨icmp_new_to_run mem queue bytes layout out,
   fun ⟨_, r⟩ => icmp_new_of_run mem queue bytes layout out r⟩

end IpEffect
