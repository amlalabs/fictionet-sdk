import FictionetLayerIp
import CodecMeaning

/-! # `icmp::Icmp::new`, the one place proofs read it

`new` makes an empty ICMP output ring: it clears the message arena
(`NO_MESSAGE`), keeps the byte arena, and takes the number of its places, and
how much of the arena it may use, from the layout. All but one slot for each reassembly are for replies.

`icmp_new_effect` states a run as `IcmpNewRun`, with the slice it fills in
`IcmpNewWitness`. It is the only proof that unfolds `icmp.Icmp.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- Witness data produced by `icmp::Icmp::new`. -/
structure IcmpNewWitness (Ms : Type) where
  queueSlice : Slice icmp.Message
  queueFilled : Slice icmp.Message
  queueBack : Slice icmp.Message → Ms

/-- Pure effect relation of `icmp::Icmp::new`. -/
structure IcmpNewRun
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w : IcmpNewWitness Ms) : Prop where
  queueMut : mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut queue =
    ok (w.queueSlice, w.queueBack)
  queueFill : core.slice.Slice.fill icmp.Message.Insts.CoreCloneClone w.queueSlice icmp.NO_MESSAGE =
    ok w.queueFilled
  queueEq : out.queue = w.queueBack w.queueFilled
  bytesEq : out.bytes = bytes
  countEq : out.count = layout.messages
  mostEq : layout.messages - layout.slots = ok out.most
  keptEq : out.kept = layout.kept_bytes
  limitEq : out.limit = layout.messages_bytes
  startEq : out.start = 0#usize
  lenEq : out.len = 0#usize
  tailEq : out.tail = 0#usize

theorem icmp_new_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : icmp.Icmp.new mem queue bytes layout = ok out) :
    ∃ w, IcmpNewRun mem queue bytes layout out w := by
  unfold icmp.Icmp.new at h
  obtain ⟨most, hmost, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨⟨queueSlice, queueBack⟩, hmut, h⟩ := CodecMeaning.bind_eq_ok h
  obtain ⟨queueFilled, hfill, h⟩ := CodecMeaning.bind_eq_ok h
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
    mostEq := hmost
    keptEq := rfl
    limitEq := rfl
    startEq := rfl
    lenEq := rfl
    tailEq := rfl
  }⟩

theorem icmp_new_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {w : IcmpNewWitness Ms}
    (r : IcmpNewRun mem queue bytes layout out w) :
    icmp.Icmp.new mem queue bytes layout = ok out := by
  unfold icmp.Icmp.new
  simp only [r.mostEq, r.queueMut, r.queueFill, Std.bind_ok, Std.uncurry_apply_pair, ok.injEq]
  cases out
  have h1 := r.queueEq; have h2 := r.bytesEq; have h3 := r.countEq
  have h4 := r.keptEq; have h5 := r.limitEq; have h6 := r.startEq; have h7 := r.lenEq; have h8 := r.tailEq
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7 h8
  rfl

/-- Characterization of `icmp::Icmp::new` in terms of `IcmpNewRun`. -/
theorem icmp_new_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (queue : Ms) (bytes : Mb) (layout : memory.Layout)
    (out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    icmp.Icmp.new mem queue bytes layout = ok out ↔
      ∃ w, IcmpNewRun mem queue bytes layout out w :=
  ⟨icmp_new_to_run mem queue bytes layout out,
   fun ⟨_, r⟩ => icmp_new_of_run mem queue bytes layout out r⟩

end IpEffect
