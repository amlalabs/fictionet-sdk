import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.TakeGeneralLesson
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Queue.OwedKeeps

/-! # `prepare` preserves the pending path lesson -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M B E R O : Type} (mem : memory.Memory M B E R O) {s t : Tcp M B E R O} {now : U64}

private theorem lesson_owed_only (lesson : Option fictionet_interface_datagrams.TooBig) :
    TcpLayerQueue.OwedOnly mem fun s => s.too_big = lesson where
  frame := fun _ _ held _ _ _ same => same.trans held
  owe := fun owe held => (owe_with_ts_keeps_lesson mem owe).trans held

/-- `prepare` preserves the pending path lesson. -/
theorem prepare_keeps_lesson {o : Option (fictionet_core.layer.Header TcpLayerTopInv.Rd)}
    (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.prepare s now = ok (o, t)) : t.too_big = s.too_big := by
  replace run := (Tcp.layer_prepare_eq mem s now).symm.trans run
  obtain ⟨⟨_, _⟩, chosen, run⟩ := Library.bind_ok_inv run
  rw [← TcpLayerQueue.choose_len_keeps (lesson_owed_only mem s.too_big) s now _ _ rfl chosen]
  walk_lesson with_reducible lesson_return

end TcpEffect.PathLesson
